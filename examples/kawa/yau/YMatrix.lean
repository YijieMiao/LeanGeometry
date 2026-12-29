module

public import YEquivalence

/-! # Trace estimates as uniform bounds in the Hermitian matrix order -/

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

theorem trace_to_matrix (hp : IsKahler p) (hq : IsKahler q) {C : ℝ}
    (ht : ∀ x, metricTrace hp q x ≤ C) (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
    metricMatrix q e z ≤ C • metricMatrix p e z := by
  have hle := matrix_le_trace_mul (metricMatrix_posDef hp e hz)
    (metricMatrix_posDef hq e hz).posSemidef
  rw [← metricTrace_apply hp q e hz, Complex.coe_smul] at hle
  exact hle.trans (smul_le_smul_of_nonneg_right (ht _)
    (metricMatrix_posDef hp e hz).posSemidef.nonneg)

theorem inverse_trace_to_matrix (hp : IsKahler p) (hq : IsKahler q) {C : ℝ} (hC : 0 < C)
    (ht : ∀ x, metricTrace hq p x ≤ C) (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
    C⁻¹ • metricMatrix p e z ≤ metricMatrix q e z := by
  have h := smul_le_smul_of_nonneg_left (trace_to_matrix hq hp ht e z hz)
    (inv_pos.mpr hC).le
  rwa [inv_smul_smul₀ hC.ne'] at h

end KAWA.Yau
