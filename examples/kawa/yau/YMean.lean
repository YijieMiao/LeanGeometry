module

public import MScalarRigidity
public import YLone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A lower mass estimate from a pointwise lower Laplacian bound

A nonnegative function attaining one has heat average at least one half
at this point after a short time depending only on the Laplacian bound.
The compactness bound on the fixed-time heat kernel then gives a lower
bound for its mass, independent of the point and function.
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

private theorem short_time (D : ℝ) :
    ∃ T : ℝ, 0 < T ∧ 1 / 2 ≤ 1 - 2 * D * T := by
  have hd : 0 < 4 * (|D| + 1) := by positivity
  refine ⟨1 / (4 * (|D| + 1)), one_div_pos.mpr hd, ?_⟩
  have h : 2 * D * (1 / (4 * (|D| + 1))) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hd).mpr (by linarith only [le_abs_self D])
  linarith only [h]

private theorem upper_mean (hp : IsKahler p) (w : FunR) (hw : ∀ y, 0 ≤ w y)
    (k : X → ℝ) (hk : Continuous k) {B : ℝ} (hB : ∀ y, k y ≤ B) :
    (∫ y, k y * w y ∂μ(hp)) ≤ B * ∫ y, w y ∂μ(hp) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hc := w.contMDiff.continuous
  rw [← integral_const_mul]
  exact integral_mono ((hk.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y ↦ mul_le_mul_of_nonneg_right (hB y) (hw y))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [ChartedSpace (Fin n → ℂ) X] in
private theorem uniform_maximum [Nonempty X] (K : X → X → ℝ)
    (hc : Continuous K.uncurry) (hp : ∀ x y, 0 < K x y) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, K x y ≤ B := by
  obtain ⟨p, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨_, hp p.1 p.2, fun x y ↦ hmax (mem_univ (x, y))⟩

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

/-- A uniform positive lower bound for the mass depends only on the metric
and the lower Laplacian bound. No upper bound on the function is required. -/
theorem maximum_mass [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : FunR, (∀ x, 0 ≤ w x) → (∃ x, w x = 1) →
      (∀ x, -D ≤ metricTrace hp (ddC n X w) x) → c ≤ ∫ x, w x ∂μ(hp) := by
  obtain ⟨T, hT, h⟩ := short_time D
  let K := heatKernel (realMetric hp) T
  have hc : Continuous K.uncurry :=
    (contMDiffOn_heatKernel (realMetric hp)).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun p ↦ ⟨hT, mem_univ p⟩)
  obtain ⟨B, hB, hmax⟩ := uniform_maximum K hc (heatKernel_pos _ hT)
  refine ⟨1 / 2 / B, div_pos (half_pos one_pos) hB, ?_⟩
  intro w hw hw1 htr
  obtain ⟨x, hx⟩ := hw1
  have hl := smoothed_lower hp w htr hT x
  rw [hx] at hl
  rw [div_le_iff₀ hB, mul_comm _ B]
  exact (h.trans hl).trans (upper_mean hp w hw (K x)
    (heatKernel_right_contMDiff _ hT x).continuous (hmax x))

end KAWA.Yau
