module

public import YLone
public import YLinear
import Mathlib.Tactic.Linarith

/-! # A uniform norm bound for the normalized inverse of the Kähler Laplacian

At a maximum of a mean-zero function, the heat-weighted integral of
the deficit from that maximum controls the maximum itself. The minimum
of the unit-time kernel is positive on the whole product by connectedness
and compactness. The same estimate for the negative function controls the
other endpoint of its range.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 260000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

private theorem weighted_deficit (hp : IsKahler p) (u : FunR)
    (hu : (∫ y, u y ∂μ(hp)) = 0) (x : X) (hx : ∀ y, u y ≤ u x)
    {m : ℝ} (k : X → ℝ) (hk : Continuous k) (hmin : ∀ y, m ≤ k y)
    (hmass : (∫ y, k y ∂μ(hp)) = 1) :
    m * μ(hp).real univ * u x ≤ u x - ∫ y, k y * u y ∂μ(hp) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi (f : X → ℝ) (h : Continuous f) : Integrable f μ(hp) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := u.contMDiff.continuous
  have hdef : Continuous (fun y ↦ u x - u y) := continuous_const.sub hc
  calc
    _ = ∫ y, m * (u x - u y) ∂μ(hp) := by
      rw [integral_const_mul, integral_sub (integrable_const _) (hi u hc), hu, sub_zero,
        integral_const, smul_eq_mul, mul_assoc]
    _ ≤ ∫ y, k y * (u x - u y) ∂μ(hp) :=
      integral_mono (hi _ (continuous_const.mul hdef)) (hi _ (hk.mul hdef))
        (fun y ↦ mul_le_mul_of_nonneg_right (hmin y) (sub_nonneg.mpr (hx y)))
    _ = _ := by
      simp_rw [mul_sub]
      rw [integral_sub ((hi k hk).mul_const (u x)) (hi (fun y ↦ k y * u y) (hk.mul hc)), integral_mul_const,
        hmass, one_mul]

private theorem deficit_upper {u s A d : ℝ} (hd : 0 < d)
    (h : d * u ≤ u - s) (hl : u - 2 * A ≤ s) : u ≤ 2 / d * A := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm u]
  exact h.trans (sub_le_comm.mp hl)

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero
variable [NeZero n] [ConnectedSpace X]

omit [NeZero n] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [ChartedSpace (Fin n → ℂ) X] [T2Space X] in
private theorem kernel_minimum (K : X → X → ℝ) (hc : Continuous K.uncurry)
    (hp : ∀ x y, 0 < K x y) : ∃ m : ℝ, 0 < m ∧ ∀ x y, m ≤ K x y := by
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨_, hp z.1 z.2, fun x y ↦ hz (mem_univ (x, y))⟩

private theorem unit_lower (hp : IsKahler p) :
    ∃ m : ℝ, 0 < m ∧ ∀ x y, m ≤ heatKernel (realMetric hp) 1 x y := by
  let K := heatKernel (realMetric hp) 1
  have hc : Continuous K.uncurry :=
    (contMDiffOn_heatKernel (realMetric hp)).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun p ↦ ⟨one_pos, mem_univ p⟩)
  exact kernel_minimum K hc (heatKernel_pos (realMetric hp) one_pos)

private theorem trace_inverse_upper (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : FunR) (A : ℝ), (∫ x, u x ∂μ(hp)) = 0 →
      (∀ x, -A ≤ metricTrace hp (ddC n X u) x) → ∀ x, u x ≤ C * A := by
  obtain ⟨m, hm, hmin⟩ := unit_lower hp
  have hv := mass_positive hp (f := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
  rw [integral_const, smul_eq_mul, mul_one] at hv
  have hd := mul_pos hm hv
  refine ⟨2 / (m * μ(hp).real univ), div_pos zero_lt_two hd, ?_⟩
  intro u A hu hl y
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty u.contMDiff.continuous.continuousOn
  have h := weighted_deficit hp u hu x (fun a ↦ hx (mem_univ a)) (m := m)
    (heatKernel (realMetric hp) 1 x) (heatKernel_right_contMDiff (realMetric hp) one_pos x).continuous
    (hmin x) (integral_heatKernel (realMetric hp) one_pos x)
  have he := smoothed_lower hp u hl one_pos x
  rw [mul_one] at he
  exact (hx (mem_univ y)).trans (deficit_upper hd h he)

/-- The uniform bound for a mean-zero potential depends only on the fixed
Kähler metric and the uniform bound on its complex Laplacian. -/
theorem trace_inverse_bound (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : FunR, (∫ x, u x ∂μ(hp)) = 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ x, |metricTrace hp (ddC n X u) x| ≤ A) → ∀ x, |u x| ≤ C * A := by
  obtain ⟨C, hC, H⟩ := trace_inverse_upper hp
  refine ⟨C, hC, ?_⟩
  intro u hu A _ hf x
  apply abs_le.mpr
  refine ⟨?_, H u A hu (fun y ↦ (abs_le.mp (hf y)).1) x⟩
  have hm : (∫ y, (-u) y ∂μ(hp)) = 0 := by
    change (∫ y, -u y ∂μ(hp)) = 0
    rw [integral_neg, hu, neg_zero]
  apply neg_le.mp
  refine H (-u) A hm ?_ x
  intro y
  rw [map_neg, map_neg]
  exact neg_le_neg (abs_le.mp (hf y)).2

omit [NeZero n] in
private theorem constant_bound (hp : IsKahler p) (f u : FunR) (c A : ℝ)
    (he : ∀ x, metricTrace hp (ddC n X u) x + c = f x) (hf : ∀ x, |f x| ≤ A) :
    |c| ≤ A := by
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty u.contMDiff.continuous.continuousOn
  obtain ⟨y, _, hy⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty u.contMDiff.continuous.continuousOn
  have hl := (complexLaplacian_maximum hp u (hx.isLocalMax univ_mem)).2
  have hr := complexLaplacian_minimum hp u (hy.isLocalMin univ_mem)
  rw [complexLaplacian_eq_trace] at hl hr
  exact abs_le.mpr ⟨by linarith only [hl, he x, (abs_le.mp (hf x)).1],
    by linarith only [hr, he y, (abs_le.mp (hf y)).2]⟩

/-- The constant term of the augmented equation has norm at most the
uniform norm of its data. The mean-zero potential is controlled linearly. -/
theorem normalized_trace_bound (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f u : FunR) (c : ℝ), (∫ x, u x ∂μ(hp)) = 0 →
      (∀ x, metricTrace hp (ddC n X u) x + c = f x) → ∀ A : ℝ, 0 ≤ A →
      (∀ x, |f x| ≤ A) → |c| ≤ A ∧ ∀ x, |u x| ≤ C * A := by
  obtain ⟨C, hC, H⟩ := trace_inverse_bound hp
  refine ⟨C * 2, mul_pos hC zero_lt_two, ?_⟩
  intro f u c hu he A hA hf
  have hc := constant_bound hp f u c A he hf
  refine ⟨hc, ?_⟩
  rw [mul_assoc]
  refine H u hu (2 * A) (mul_nonneg zero_le_two hA) ?_
  intro x
  rw [eq_sub_iff_add_eq.mpr (he x), two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) hc)

/-- The same metric-dependent constant works for all smooth data. The
unique pair is chosen before the bound on the data. -/
theorem normalized_trace_unique_bound (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : FunR, ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hp)) = 0 ∧
      (∀ x, metricTrace hp (ddC n X z.1) x + z.2 = f x) ∧
      ∀ A : ℝ, 0 ≤ A → (∀ x, |f x| ≤ A) → |z.2| ≤ A ∧ ∀ x, |z.1 x| ≤ C * A := by
  obtain ⟨C, hC, H⟩ := normalized_trace_bound hp
  refine ⟨C, hC, fun f ↦ ?_⟩
  obtain ⟨z, ⟨hm, he⟩, hz⟩ := normalized_trace_unique hp f
  exact ⟨z, ⟨hm, he, H f z.1 z.2 hm he⟩, fun w hw ↦ hz w ⟨hw.1, hw.2.1⟩⟩

end KAWA.Elliptic
