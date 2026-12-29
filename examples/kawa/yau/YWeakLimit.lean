module

public import MAdjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # A weak complex Laplacian bound at a uniform limit

Only the test function is differentiated at the limit. The approximating
smooth potentials need no derivative convergence.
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

/-- A uniform bound for complex Laplacians passes to the distributional
pairing against every smooth test function. -/
theorem weak_limit (hp : IsKahler p) (v : ℕ → FunR) (f : X → ℝ)
    (hf : Continuous f) (ht : TendstoUniformly (fun i ↦ ⇑(v i)) f atTop)
    (D : ℝ) (hb : ∀ i x, |metricTrace hp (ddC n X (v i)) x| ≤ D) :
    ∀ g : FunR, |∫ x, metricTrace hp (ddC n X g) x * f x ∂μ(hp)| ≤
      D * ∫ x, |g x| ∂μ(hp) := by
  intro g
  let a := metricTrace hp (ddC n X g)
  have ha := a.contMDiff.continuous
  have hlim : Tendsto (fun i ↦ ∫ x, a x * v i x ∂μ(hp)) atTop
      (𝓝 (∫ x, a x * f x ∂μ(hp))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖a x‖ * (‖f x‖ + 1))
      (Eventually.of_forall fun i ↦ (ha.mul (v i).contMDiff.continuous).aestronglyMeasurable)
      ?_ (integrable_of_continuous_riemannianVolumeMeasure _ (ha.norm.mul (hf.norm.add continuous_const)))
      (Eventually.of_forall fun x ↦ (ht.tendsto_at x).const_mul (a x))
    filter_upwards [Metric.tendstoUniformly_iff.mp ht 1 one_pos] with i hi
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := hi x
    rw [dist_comm,dist_eq_norm] at h
    linarith only [h,norm_sub_norm_le (v i x) (f x)]
  apply le_of_tendsto hlim.abs
  refine Eventually.of_forall fun i ↦ ?_
  have hcomm : (∫ x, a x * v i x ∂μ(hp)) = ∫ x, g x * metricTrace hp (ddC n X (v i)) x ∂μ(hp) := by
    simp_rw [mul_comm (a _)]
    exact integral_mul_trace_ddC_comm hp (v i) g
  change |∫ x, a x * v i x ∂μ(hp)| ≤ _
  rw [hcomm, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  have hg := g.contMDiff.continuous
  have hv := (metricTrace hp (ddC n X (v i))).contMDiff.continuous
  apply integral_mono
    (integrable_of_continuous_riemannianVolumeMeasure _ (hg.mul hv).abs)
    (integrable_of_continuous_riemannianVolumeMeasure _ (continuous_const.mul hg.abs))
  intro x
  change |g x * metricTrace hp (ddC n X (v i)) x| ≤ D * |g x|
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb i x) (abs_nonneg _)

end KAWA.Yau
