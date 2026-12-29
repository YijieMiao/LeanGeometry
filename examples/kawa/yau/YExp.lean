module

public import YPath

/-! # A supporting affine function for the exponential transform -/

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

/-- At each point subtract the tangent line to the exponential. Its global
minimum there controls the complex Laplacian of the transformed potential. -/
theorem exp_lower (hp : IsKahler p) (u : FunR) (A m : ℝ) (_hA : 0 < A) :
    ∃ w : FunR, (∀ x, w x = Real.exp (-A * (u x - m))) ∧
      ∀ x, -(A * w x) * metricTrace hp (ddC n X u) x ≤ metricTrace hp (ddC n X w) x := by
  let v : FunR := (-A) • (u - ContMDiffMap.const m)
  let w : FunR := ⟨fun x ↦ Real.exp (v x),
    (contMDiff_iff_contDiff.mpr Real.contDiff_exp).comp v.contMDiff⟩
  refine ⟨w, fun _ ↦ rfl, fun x ↦ ?_⟩
  have hmin : IsLocalMin (⇑(w + (A * w x) • u)) x := by
    apply Eventually.of_forall
    intro y
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v y - v x)) (Real.exp_pos (v x)).le
    rw [← Real.exp_add, add_sub_cancel] at h
    change w x * (-A * (u y - m) - -A * (u x - m) + 1) ≤ w y at h
    change w x + A * w x * u x ≤ w y + A * w x * u y
    linarith only [h]
  have h := complexLaplacian_minimum hp _ hmin
  rw [complexLaplacian_eq_trace, map_add, map_smul, map_add, map_smul] at h
  change 0 ≤ metricTrace hp (ddC n X w) x + A * w x * metricTrace hp (ddC n X u) x at h
  rw [neg_mul]
  exact neg_le_iff_add_nonneg.mpr h

end KAWA.Yau
