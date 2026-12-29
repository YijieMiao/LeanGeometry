module

public import RIntrinsic
import LeanGeometry.Geometry.Kahler.NefAndBig

/-! # KAWA p. 9, nef intersection on the regular part

Strictly positive perturbations of the ambient class pull back to
semipositive forms. The polynomial limit needs no uniform bound on the
density near the singular locus of the variety.
-/

public section
noncomputable section
namespace KAWA.CT
open MeasureTheory DifferentialGeometry Set Filter IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "J" => realEuclideanModel m
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J Y (realMetric h)
local notation "ν" => modelHaar («E» := E)

open scoped ComplexOrder MatrixOrder
variable [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {b : ↥(closedForms m Y)}

private theorem pull_positive_nonnegative (hb : IsKahler b) (f : F)
    {q : ↥(closedForms n X)} (hk : IsKahler q) :
    0 ≤ topPowerIntegral hb (holomorphicPull f q) := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply integral_nonneg
  intro y
  let e := achart P y
  have he : y ∈ e.val.source := mem_chart_source _ _
  let j := achart Q (f y)
  have hj : f (e.val.symm (e.val y)) ∈ j.val.source := by
    rw [e.val.left_inv he]; exact mem_chart_source _ _
  rw [relativeDet_chart hb _ e he,metricMatrix_holomorphicPull f q e j (e.val.map_source he) hj]
  apply div_nonneg _ (metricMatrix_det_pos hb _ (e.val.map_source he)).le
  exact (Complex.nonneg_iff.mp ((metricMatrix_posDef hk j (j.val.map_source hj)).posSemidef.conjTranspose_mul_mul_same _).det_nonneg).1


theorem nef_pull_nonnegative (hp : IsKahler p) (hb : IsKahler b) (f : F)
    (ha : IsNef n X (classOf n X α)) :
    0 ≤ topPowerIntegral hb (holomorphicPull f α) := by
  obtain ⟨q,_,he⟩ := topPowerIntegral_polynomial hb (holomorphicPull f α) (holomorphicPull f p)
  have hs : Ioi (0 : ℝ) ⊆ {t | 0 ≤ q.eval t} := by
    intro t ht
    have hm : classOf n X (α + t • p) ∈ kahlerCone n X := by
      rw [map_add]
      exact nef_add_kahler n X _ _ ha ⟨_,hp.smul ht,rfl⟩
    obtain ⟨a,hk,hc⟩ := hm
    change 0 ≤ q.eval t
    rw [he]
    have hh : classOf m Y (holomorphicPull f a) =
        classOf m Y (holomorphicPull f α + t • holomorphicPull f p) := by
      rw [map_add,map_smul,← holomorphicPullClass_apply,← holomorphicPullClass_apply,
        ← holomorphicPullClass_apply,hc,map_add,map_smul,map_add,map_smul]
    rw [← topPowerIntegral_eq_of_class_eq hb hh]
    exact pull_positive_nonnegative hb f hk
  have h := closure_minimal hs (isClosed_le continuous_const q.continuous)
  rw [closure_Ioi] at h
  have hh : 0 ≤ q.eval 0 := h (Set.mem_Ici.mpr le_rfl)
  rwa [he,zero_smul,add_zero] at hh

theorem regularIntegral_nef_nonnegative [PreconnectedSpace Y]
    (hp : IsKahler p) (hb : IsKahler b) {V : Set X} {D : Set Y} {r : X → Y}
    {f : F} (h : OverRegular V f D r) (ha : IsNef n X (classOf n X α)) :
    0 ≤ regularIntegral m V α := by
  rw [integral_on_resolution hb α h]
  exact nef_pull_nonnegative hp hb f ha

end KAWA.CT
