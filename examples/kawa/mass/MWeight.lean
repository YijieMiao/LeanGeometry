module

public import MProbePair
public import RDensity
public import RChartIntegral

/-! # Compensating for the metric volume density of a coordinate test -/

public section
noncomputable section
namespace KAWA.Mass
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

open scoped Distributions
open KAWA.CT

/-- Divide the test by the density on its support. No regularity of the
coordinate matrix is required beyond the open chart target. -/
@[expose] def normalize (hp : IsKahler p) (e : Chart n X) :
    𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ]
      𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) where
  toFun φ := by
    let f := fun z ↦ (modelFactor n * (metricMatrix p e z).det.re)⁻¹
    refine ⟨fun z ↦ φ z * f z, contDiff_iff_contDiffAt.mpr ?_, φ.hasCompactSupport.mul_right,
      (closure_mono (Function.support_mul_subset_left _ _)).trans φ.tsupport_subset⟩
    intro z
    by_cases h : z ∈ tsupport φ
    · have hz : z ∈ e.val.target := φ.tsupport_subset h
      exact φ.contDiff.contDiffAt.mul ((contDiffAt_const.mul
        (metricMatrix_det_smooth hp e hz)).inv
        (mul_pos (modelFactor_pos n) (metricMatrix_det_pos hp e hz)).ne')
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport _ |>.isOpen_compl |>.mem_nhds h] with y hy
      exact (congrArg (· * f y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_mul _)
  map_add' := by
    intro φ ψ
    ext z
    exact add_mul (φ z) (ψ z) _
  map_smul' := by
    intro r φ
    ext z
    exact mul_assoc r (φ z) _

theorem normalize_apply (hp : IsKahler p) (e : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (z : V) :
    normalize hp e φ z = φ z * (modelFactor n * (metricMatrix p e z).det.re)⁻¹ := rfl

theorem normalize_pos (hp : IsKahler p) (e : Chart n X)
    (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (hφ : ∀ z, 0 ≤ φ z) (z : V) :
    0 ≤ normalize hp e φ z := by
  rw [normalize_apply]
  by_cases h : z ∈ tsupport φ
  · exact mul_nonneg (hφ z) (inv_nonneg.mpr (mul_pos (modelFactor_pos n)
      (metricMatrix_det_pos hp e (φ.tsupport_subset h))).le)
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]

end KAWA.Mass
