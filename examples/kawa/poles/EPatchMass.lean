module

public import SectionLocalPull
import all SectionLocalPull

/-! # Pullback mass from a single patch

Generalize the local estimate in SectionLocalPull to arbitrary Kähler
representatives uniformly dominating a fixed metric on an open set.
No flow or global lower bound for this family is used.
-/

public section
noncomputable section
namespace KAWA.CT
open Matrix Complex Set Filter IsManifold Function
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)

open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel m) Y (realMetric h)


theorem uniform_patch_integral (hp : IsKahler p) (hb : IsKahler b) (f : F) {y : Y}
    (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) {U : Set X} (ho : IsOpen U)
    (hU : f y ∈ U) {D : ℝ} (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ↥(closedForms n X), IsKahler w →
      (∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ U →
        D • metricMatrix p i z ≤ metricMatrix w i z) →
      A ≤ topPowerIntegral hb (holomorphicPull f w) := by
  let a := D • holomorphicPull f p
  have hy' : 0 < relativeDet hb a y := by
    let e := achart P y
    have hz := e.val.map_source (show y ∈ e.val.source from mem_chart_source _ _)
    have hm' : (metricMatrix a e (e.val y)).PosDef := by
      unfold a
      rw [metricMatrix_smul]
      exact (pull_positive hp f h).smul hD
    rw [relativeDet_chart hb a e (mem_chart_source _ _)]
    exact div_pos (Complex.pos_iff.mp hm'.det_pos).1 (metricMatrix_det_pos hb e hz)
  let c := relativeDet hb a y / 2
  have hc : 0 < c := half_pos hy'
  let W := (f ⁻¹' U) ∩ {z | c < relativeDet hb a z}
  have hw' : IsOpen W :=
    (ho.preimage f.contMDiff.continuous).inter (isOpen_lt continuous_const (continuous_relativeDet hb a))
  have hn : W.Nonempty := ⟨y,hU,half_lt_self hy'⟩
  let : IsFiniteMeasure μ(hb) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : (μ(hb)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hμ : 0 < (μ(hb)).real W :=
    ENNReal.toReal_pos (hw'.measure_pos _ hn).ne' (measure_ne_top _ _)
  refine ⟨(m.factorial : ℝ) * ((μ(hb)).real W * c),
    mul_pos (factorial_pos_real _) (mul_pos hμ hc),?_⟩
  intro w hw hm
  let q := holomorphicPull f w
  have he : (μ(hb)).real W * c = ∫ z, W.indicator (fun _ ↦ c) z ∂μ(hb) := by
    rw [integral_indicator hw'.measurableSet,setIntegral_const,smul_eq_mul]
  rw [he,topPowerIntegral]
  apply mul_le_mul_of_nonneg_left _ (factorial_pos_real _).le
  apply integral_mono ((integrable_const c).indicator hw'.measurableSet)
    ((continuous_relativeDet hb q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro z
  let e := achart P z
  have hz : z ∈ e.val.source := mem_chart_source _ _
  have hz' := e.val.map_source hz
  have hb' := metricMatrix_det_pos hb e hz'
  rw [relativeDet_chart hb q e hz]
  by_cases hzW : z ∈ W
  · rw [indicator_of_mem hzW]
    refine hzW.2.le.trans ?_
    rw [relativeDet_chart hb a e hz]
    apply div_le_div_of_nonneg_right _ hb'.le
    have ha : (metricMatrix a e (e.val z)).PosDef := by
      have ha' : (metricMatrix a e (e.val z)).PosSemidef := by
        unfold a
        rw [metricMatrix_smul]
        exact (pull_nonneg hp f e hz').smul hD.le
      apply ha'.posDef_iff_isUnit.mpr
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      have ht' := hc.trans hzW.2
      rw [relativeDet_chart hb a e hz] at ht'
      intro hz₀
      simp [hz₀] at ht'
    refine (Complex.le_def.mp (det_le_det_of_posDef ha ?_)).1
    let i := achart Q (f z)
    have hi : f (e.val.symm (e.val z)) ∈ i.val.source := by
      rw [e.val.left_inv hz]
      exact mem_chart_source _ _
    have hpU : i.val.symm (i.val (f (e.val.symm (e.val z)))) ∈ U := by
      rw [i.val.left_inv hi,e.val.left_inv hz]
      exact hzW.1
    unfold a q
    rw [metricMatrix_smul,metricMatrix_holomorphicPull f p e i hz' hi,
      metricMatrix_holomorphicPull f w e i hz' hi]
    apply Matrix.le_iff.mpr
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.le_iff.mp (hm i _ (i.val.map_source hi) hpU)).conjTranspose_mul_mul_same _
  rw [indicator_of_notMem hzW]
  exact div_nonneg (Complex.nonneg_iff.mp
    (pull_nonneg hw f e hz').det_nonneg).1 hb'.le

end KAWA.CT
