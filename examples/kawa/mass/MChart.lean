module

public import MWeight

/-! # Global evaluation of localized alternating probes -/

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
open KAWA.CT IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Multilinear.Coordinates
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "ν" => modelHaar («E» := E)

/-- Translation invariant volume in product coordinates with the real
model basis normalization of the metric volume integral. -/
@[expose] def coordHaar (m : ℕ) : Measure (Fin m → ℂ) :=
  letI : MeasurableSpace (EuclideanSpace ℂ (Fin m)) := borel _
  Measure.map (euclideanModelEquiv m).symm
    (modelHaar («E» := EuclideanSpace ℂ (Fin m)))

instance coordHaar_isAddHaarMeasure (m : ℕ) : (coordHaar m).IsAddHaarMeasure :=
  letI : MeasurableSpace (EuclideanSpace ℂ (Fin m)) := borel _
  letI : BorelSpace (EuclideanSpace ℂ (Fin m)) := ⟨rfl⟩
  (euclideanModelEquiv m).symm.isAddHaarMeasure_map (modelHaar («E» := EuclideanSpace ℂ (Fin m)))

/-- A single coordinate test paired against a global closed form is the
ordinary integral of the corresponding coefficient, with no density left. -/
theorem pair_probePair (hp : IsKahler p) (a : X) (v w : V)
    (φ : 𝓓(⟨(achart V a).val.target, (achart V a).val.open_target⟩, ℝ))
    (b : ↥(closedForms n X)) :
    pair hp (probePair (achart V a) v w (normalize hp (achart V a) φ)) b =
      ∫ z, φ z * b.val (achart V a) z ![v, w] ∂coordHaar n := by
  let e := achart V a
  let L := probePair e v w (normalize hp e φ)
  let f : V → ℝ := fun z ↦ φ z * b.val e z ![v,w]
  let c := (euclideanModelEquiv n).symm
  have hc : MeasurableEmbedding c := c.toHomeomorph.measurableEmbedding
  have hs := measurableSet_extChartAt_target (I := J) a
  have h := chart_integral_density_mul hp a hs Subset.rfl (L b).contMDiff.continuous
  rw [PartialEquiv.symm_image_target_eq_source, extChartAt_source] at h
  change (∫ x, L b x ∂μ(hp)) = ∫ z, f z ∂Measure.map c ν
  rw [hc.integral_map, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (chartAt V a).source) (fun x hx ↦ probePair_eq_zero e v w _ b hx), h]
  have hout : ∀ z ∉ (extChartAt J a).target, f (c z) = 0 := by
    intro z hz
    have ht : c z ∉ tsupport φ := by
      intro hu
      apply hz
      rw [extChartAt_target]
      exact ⟨φ.tsupport_subset hu, c.symm.surjective z⟩
    simp only [f, image_eq_zero_of_notMem_tsupport ht, zero_mul]
  refine (setIntegral_congr_fun hs ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hout)
  intro z hz
  have ht : c z ∈ e.val.target := by
    rw [extChartAt_target] at hz
    exact hz.1
  dsimp only
  rw [chartDensity_eq_modelFactor_mul hp a hz]
  change (modelFactor n * (metricMatrix p e (c z)).det.re) *
    (probePair e v w (normalize hp e φ) b (e.val.symm (c z))) =
    φ (c z) * b.val e (c z) ![v,w]
  rw [probePair_apply_symm e _ _ _ _ ht, normalize_apply, ← mul_assoc,
    mul_comm (φ _), ← mul_assoc, mul_inv_cancel₀
      (mul_pos (modelFactor_pos n) (metricMatrix_det_pos hp e ht)).ne', one_mul]

end KAWA.Mass
