module

public import MScalarRigidity
public import YDensity
public import YLone
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Approximation of finite measures by smooth nonnegative densities

The mass is preserved at every positive time. For each fixed smooth test,
the two signs of its Laplacian give a linear bound for the error.
-/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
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

private theorem test_lower (hp : IsKahler p) (g : FunR) :
    ∃ A : ℝ, ∀ x, -A ≤ metricTrace hp (ddC n X g) x := by
  obtain ⟨A, h⟩ := isCompact_univ.exists_bound_of_continuousOn
    (metricTrace hp (ddC n X g)).contMDiff.continuous.continuousOn
  refine ⟨A, fun x ↦ ?_⟩
  exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using h x (mem_univ x))).1

private theorem integrate_lower (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] (k : X → X → ℝ) (hk : Continuous k.uncurry)
    (g : FunR) (c : ℝ) (h : ∀ x, g x - c ≤ ∫ y, k x y * g y ∂μ(hp)) :
    (∫ x, g x ∂ν) - ν.real univ * c ≤ ∫ x, ∫ y, k x y * g y ∂μ(hp) ∂ν := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hg := g.contMDiff.continuous
  have hc : Continuous (Function.uncurry fun x y ↦ k x y * g y) :=
    hk.mul (hg.comp continuous_snd)
  have hcont : Continuous (fun x ↦ ∫ y, k x y * g y ∂μ(hp)) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := fun x y ↦ k x y * g y) isCompact_univ hc.continuousOn
      (fun _ y _ hy ↦ (hy (mem_univ y)).elim))
  have hi : Integrable (fun x ↦ ∫ y, k x y * g y ∂μ(hp)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable g ν := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono (hi'.sub (integrable_const c)) hi h
  simpa only [Pi.sub_apply, integral_sub hi' (integrable_const c),
    integral_const, smul_eq_mul] using hm

private theorem squeeze_test {f : ℝ → ℝ} (L M A B : ℝ)
    (h : ∀ t : ℝ, 0 < t → L - M * (2 * A * t) ≤ f t)
    (h' : ∀ t : ℝ, 0 < t → -L - M * (2 * B * t) ≤ -f t) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun t ↦ L - M * (2 * A * t)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).sub ((ht.const_mul (2 * A)).const_mul M)
  have hu : Tendsto (fun t ↦ L + M * (2 * B * t)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add ((ht.const_mul (2 * B)).const_mul M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change f t ≤ L + M * (2 * B * t)
    linarith only [h' t ht]

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

private theorem test_inequality [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] (g : FunR) :
    ∃ A : ℝ, ∀ t : ℝ, 0 < t → (∫ x, g x ∂ν) - ν.real univ * (2 * A * t) ≤
      ∫ x, ∫ y, heatKernel (realMetric hp) t x y * g y ∂μ(hp) ∂ν := by
  obtain ⟨A, hA⟩ := test_lower hp g
  refine ⟨A, fun t ht ↦ integrate_lower hp ν _ ?_ g _ (smoothed_lower hp g hA ht)⟩
  exact (contMDiffOn_heatKernel (realMetric hp)).continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun p ↦ ⟨ht, mem_univ p⟩)

/-- Every finite Borel measure is a weak limit on smooth tests of smooth
nonnegative densities of the same total mass. The family of densities is
chosen before the test function. -/
theorem heat_approximation [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] :
    ∃ ρ : ℝ → FunR, (∀ t : ℝ, 0 < t →
      (∀ x, 0 ≤ ρ t x) ∧ (∫ x, ρ t x ∂μ(hp)) = ν.real univ) ∧
      ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * ρ t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x ∂ν)) := by
  classical
  choose σ hσ using fun t : Ioi (0 : ℝ) ↦ heat_density_of_pos hp ν t.property
  let ρ : ℝ → FunR := fun t ↦ if ht : 0 < t then σ ⟨t, ht⟩ else 0
  have pairing (t : ℝ) (ht : 0 < t) (g : FunR) :
      (∫ x, ∫ y, heatKernel (realMetric hp) t x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ t y ∂μ(hp) := by
    simp only [ρ, dite_eq_left ht]
    exact (hσ ⟨t, ht⟩).2 g
  refine ⟨ρ, ?_, ?_⟩
  · intro t ht
    constructor
    · intro x
      simp only [ρ, dite_eq_left ht]
      rw [(hσ ⟨t, ht⟩).1 x]
      exact integral_nonneg (fun y ↦ heatKernel_nonneg _ ht y x)
    · have h := pairing t ht (ContMDiffMap.const 1)
      change (∫ x, ∫ y, heatKernel (realMetric hp) t x y * 1 ∂μ(hp) ∂ν) =
        ∫ y, 1 * ρ t y ∂μ(hp) at h
      simpa only [mul_one, one_mul, integral_heatKernel (realMetric hp) ht, integral_const,
        smul_eq_mul] using h.symm
  · intro g
    obtain ⟨A, hA⟩ := test_inequality hp ν g
    obtain ⟨B, hB⟩ := test_inequality hp ν (-g)
    refine squeeze_test _ (ν.real univ) A B ?_ ?_
    · exact fun t ht ↦ (hA t ht).trans_eq (pairing t ht g)
    · intro t ht
      have hh := (hB t ht).trans_eq (pairing t ht (-g))
      change (∫ x, -g x ∂ν) - ν.real univ * (2 * B * t) ≤
        ∫ x, -g x * ρ t x ∂μ(hp) at hh
      simpa only [neg_mul, integral_neg] using hh

end KAWA.Yau
