module

public import MScalarRigidity
public import YHeat
public import LeanGeometry.Geometry.Kahler.MetricTracePositive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! # A uniform integral bound for normalized Kähler potentials

At a maximum the time integral of the smoothed background trace is bounded
below by minus the dimension times the duration. At positive time a strictly positive minimum
of the kernel on the product controls the unweighted integral.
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

private theorem trace_lower (hp : IsKahler p) (u : FunR)
    (hu : IsKahler (p + ddC n X u)) (y : X) :
    -(n : ℝ) ≤ metricTrace hp (ddC n X u) y := by
  have h := metricTrace_nonneg hp hu y
  rw [map_add] at h
  change 0 ≤ metricTrace hp p y + metricTrace hp (ddC n X u) y at h
  rw [metricTrace_self hp y, add_comm] at h
  exact neg_le_iff_add_nonneg.mpr h

private theorem mean_lower (hp : IsKahler p) (u : FunR)
    {A : ℝ} (hu : ∀ y, -A ≤ metricTrace hp (ddC n X u) y)
    (k : X → ℝ) (hk : Continuous k)
    (hn : ∀ y, 0 ≤ k y) (hm : (∫ y, k y ∂μ(hp)) = 1) :
    -A ≤ ∫ y, k y * metricTrace hp (ddC n X u) y ∂μ(hp) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hf := (metricTrace hp (ddC n X u)).contMDiff.continuous
  calc
    _ = ∫ y, k y * -A ∂μ(hp) := by rw [integral_mul_const, hm, one_mul]
    _ ≤ _ := integral_mono ((hk.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hk.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y ↦ mul_le_mul_of_nonneg_left (hu y) (hn y))

private theorem time_lower {A T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    (hi : IntervalIntegrable (fun t ↦ f (T - t)) volume 0 T)
    (hl : ∀ t ∈ Ioc (0 : ℝ) T, -A ≤ f t) :
    -A * T ≤ ∫ t in Ioc (0 : ℝ) T, f t := by
  have hi' : IntervalIntegrable f volume 0 T := by
    simpa only [sub_zero, sub_self, sub_sub_cancel] using (hi.comp_sub_left T).symm
  have h := setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne hl
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hi')
  simpa only [Real.volume_real_Ioc_of_le hT.le, sub_zero] using h

private theorem last_mean (hp : IsKahler p) (u : FunR) (hu : ∀ y, u y ≤ 0)
    (k : X → ℝ) (hk : Continuous k) {m : ℝ} (hm : ∀ y, m ≤ k y) :
    m * (∫ y, |u y| ∂μ(hp)) ≤ -(∫ y, k y * u y ∂μ(hp)) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hc := u.contMDiff.continuous
  rw [← integral_const_mul, ← integral_neg]
  refine integral_mono ((continuous_const.mul hc.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hk.mul hc).neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro y
  change m * |u y| ≤ -(k y * u y)
  rw [abs_of_nonpos (hu y), ← mul_neg]
  exact mul_le_mul_of_nonneg_right (hm y) (neg_nonneg.mpr (hu y))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [ChartedSpace (Fin n → ℂ) X] in
private theorem uniform_minimum [Nonempty X] (K : X → X → ℝ)
    (hc : Continuous K.uncurry) (hp : ∀ x y, 0 < K x y) :
    ∃ m : ℝ, 0 < m ∧ ∀ x y, m ≤ K x y := by
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨_, hp p.1 p.2, fun x y ↦ hmin (mem_univ (x, y))⟩

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

/-- A pointwise lower Laplacian bound controls the drop under heat evolution.
The factor two converts the complex Laplacian to the real one. -/
theorem smoothed_lower [NeZero n] (hp : IsKahler p) (u : FunR) {A : ℝ}
    (hu : ∀ y, -A ≤ metricTrace hp (ddC n X u) y) {T : ℝ} (hT : 0 < T) (x : X) :
    u x - 2 * A * T ≤ ∫ y, heatKernel (realMetric hp) T x y * u y ∂μ(hp) := by
  let K := heatKernel (realMetric hp)
  let f := metricTrace hp (ddC n X u)
  have hi : IntervalIntegrable (fun s ↦ ∫ y, K (T - s) x y * f y ∂μ(hp)) volume 0 T :=
    intervalIntegrable_integral_heatKernel_mul (realMetric hp)
      (F := fun _ ↦ f) hT.le x (f.contMDiff.continuous.comp continuous_snd).continuousOn
  have hl := time_lower (A := A) hT (fun t ↦ ∫ y, K t x y * f y ∂μ(hp)) hi fun t ht ↦
    mean_lower hp u hu (K t x) (heatKernel_right_contMDiff _ ht.1 x).continuous
      (heatKernel_nonneg _ ht.1 x) (integral_heatKernel _ ht.1 x)
  have hh := heat_pairing_of_pos hp u x hT
  change 2 * (∫ t in Ioc (0 : ℝ) T, ∫ y, K t x y * f y ∂μ(hp)) =
    (∫ y, K T x y * u y ∂μ(hp)) - u x at hh
  change u x - 2 * A * T ≤ ∫ y, K T x y * u y ∂μ(hp)
  linarith only [hl, hh]

/-- A uniform lower bound for the background Laplacian gives a uniform L¹
bound on all potentials normalized to have maximum zero. -/
theorem potential_l1_of_trace_lower [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (A : ℝ) :
    ∃ C : ℝ, ∀ u : FunR, (∀ y, -A ≤ metricTrace hp (ddC n X u) y) →
      (∀ x, u x ≤ 0) → (∃ x, u x = 0) → (∫ x, |u x| ∂μ(hp)) ≤ C := by
  let K := heatKernel (realMetric hp)
  have hc : Continuous (K 1).uncurry :=
    (contMDiffOn_heatKernel (realMetric hp)).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun p ↦ ⟨one_pos, mem_univ p⟩)
  obtain ⟨m, hm, hmin⟩ := uniform_minimum (K 1) hc (heatKernel_pos _ one_pos)
  refine ⟨2 * A / m, ?_⟩
  intro u hu hn hmax
  obtain ⟨x, hx⟩ := hmax
  have hh := smoothed_lower hp u hu one_pos x
  rw [hx, zero_sub, mul_one] at hh
  have he := last_mean hp u hn (K 1 x) (heatKernel_right_contMDiff _ one_pos x).continuous
    (hmin x)
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm _ m]
  apply he.trans
  simpa only [neg_neg] using neg_le_neg hh

/-- All smooth Kähler potentials with maximum zero have uniformly bounded
L¹ norm relative to the background metric. The constant is chosen before
both the potential and its maximizing point. -/
theorem potential_l1 [NeZero n] [ConnectedSpace X] (hp : IsKahler p) :
    ∃ C : ℝ, ∀ u : FunR, IsKahler (p + ddC n X u) →
      (∀ x, u x ≤ 0) → (∃ x, u x = 0) → (∫ x, |u x| ∂μ(hp)) ≤ C := by
  obtain ⟨C, hC⟩ := potential_l1_of_trace_lower hp n
  exact ⟨C, fun u hu ↦ hC u (trace_lower hp u hu)⟩

end KAWA.Yau
