module

public import LeanGeometry.Geometry.Kahler.VolumeRigidity
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import all FSIntegralGram

/-! # Integrating over a dense chart of a compact complex surface in Example 3.16 -/

public section
noncomputable section
namespace KAWA

open MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

attribute [local instance] realEuclideanModel_manifold
local notation "J" => realEuclideanModel 2
variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms 2 X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem surface_haar_normalization :
    let b := (chartModelBasis E).map (euclideanModelEquiv 2).symm.toLinearEquiv
    (4 : ℝ≥0∞) • (volume : Measure E) =
      ENNReal.ofReal (Real.sqrt (realGram b 1).det) • (modelHaar («E» := E)) := by
  intro b
  have hd : Module.finrank ℝ E = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E]
    simp [Complex.finrank_real_complex]
  have he : realGram b 1 = (2 : ℝ) • Matrix.gram ℝ (chartModelBasis E) := by
    ext i j
    rw [realGram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.gram_apply,
      Matrix.one_mulVec]
    congr 1
    rw [PiLp.inner_apply]
    simp [dotProduct,b,mul_comm,Fin.sum_univ_two]
  have hs : Real.sqrt (2 ^ 4) = 4 := by
    rw [show (2:ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  rw [he,Matrix.det_smul,Fintype.card_fin,congrArg (fun i ↦ (2:ℝ)^i) hd,Real.sqrt_mul (by norm_num),
    hs,ENNReal.ofReal_mul (by norm_num),haar_gram (chartModelBasis E),smul_smul]
  norm_num [modelHaar]

private theorem surface_chart_integral (hw : IsKahler w) (a : X) (F : X → ℝ≥0∞)
    (hF : Measurable F) (hs : ∀ x, x ∉ (chartAt V a).source → F x = 0) :
    (∫⁻ x, F x ∂μ(hw)) =
      ∫⁻ y in (extChartAt J a).target,
        ENNReal.ofReal (chartDensity (realMetric hw) a ((extChartAt J a).symm y)) *
          F ((extChartAt J a).symm y) ∂(modelHaar («E» := E)) := by
  rw [riemannianVolumeMeasure_def,
    riemannianMeasure_lintegral_eq_chartLocalMeasure_of_hasCompactSupport
      (realMetric hw) (chartAtlasPOU J X) (chartAtlasPOU_isSubordinate J X) a hF
        (HasCompactSupport.of_compactSpace _) hs]
  exact chartLocalMeasure_lintegral (realMetric hw) a hF

private theorem ae_coord_ne (i : Fin 2) :
    ∀ᵐ y : E ∂(modelHaar («E» := E)), y.ofLp i ≠ 0 := by
  let p : E →ₗ[ℝ] ℂ := (LinearMap.proj i).comp (euclideanModelEquiv 2).symm.toLinearEquiv.toLinearMap
  have hp : LinearMap.ker p ≠ ⊤ := by
    intro h
    have hm : (euclideanModelEquiv 2) (fun _ ↦ 1) ∈ LinearMap.ker p := h ▸ Submodule.mem_top
    change (1 : ℂ) = 0 at hm
    exact one_ne_zero hm
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_submodule (modelHaar («E» := E)) (LinearMap.ker p) hp

private theorem ae_chart_mem (hw : IsKahler w) (e : Chart 2 X)
    (htarget : ∀ f : Chart 2 X, f.val.target = univ)
    (hdense : ∀ (f : Chart 2 X) (z : V), z 0 ≠ 0 → z 1 ≠ 0 → f.val.symm z ∈ e.val.source) (a : X) :
    ∀ᵐ x ∂μ(hw), x ∈ (chartAt V a).source → x ∈ e.val.source := by
  let A := (chartAt V a).source
  let B := e.val.source
  let F : X → ℝ≥0∞ := (A \ B).indicator (fun _ ↦ 1)
  have hAB : MeasurableSet (A \ B) := (chartAt V a).open_source.measurableSet.diff
    e.val.open_source.measurableSet
  have hF : Measurable F := measurable_const.indicator hAB
  have hs (x : X) (hx : x ∉ (chartAt V a).source) : F x = 0 := by
    exact indicator_of_notMem (fun h : x ∈ A \ B ↦ hx h.1) _
  have ht : (extChartAt J a).target = univ := by
    rw [extChartAt_target,show (chartAt V a).target = univ from htarget (achart V a),preimage_univ,univ_inter,ModelWithCorners.range_eq_univ]
  rw [ae_iff]
  simp only [not_imp]
  change μ(hw) (A \ B) = 0
  rw [← lintegral_indicator_one hAB]
  change (∫⁻ x, F x ∂μ(hw)) = 0
  rw [surface_chart_integral hw a F hF hs,ht,Measure.restrict_univ]
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
  filter_upwards [ae_coord_ne 0,ae_coord_ne 1] with y h₀ h₁
  have hh : (extChartAt J a).symm y ∈ B := hdense (achart V a) y.ofLp h₀ h₁
  rw [show F _ = 0 from indicator_of_notMem (fun h : (extChartAt J a).symm y ∈ A \ B ↦ h.2 hh) _,mul_zero]

private theorem surface_chart_mass (hw : IsKahler w) (e : Chart 2 X)
    (htarget : ∀ f : Chart 2 X, f.val.target = univ)
    (hdense : ∀ (f : Chart 2 X) (z : V), z 0 ≠ 0 → z 1 ≠ 0 → f.val.symm z ∈ e.val.source)
    (a : X) (hae : achart V a = e) :
    μ(hw) univ = ∫⁻ y : E, ENNReal.ofReal
      (chartDensity (realMetric hw) a ((extChartAt J a).symm y)) ∂(modelHaar («E» := E)) := by
  let B := e.val.source
  let F : X → ℝ≥0∞ := B.indicator (fun _ ↦ 1)
  have he : chartAt V a = e.val :=
    congrArg Subtype.val hae
  have hF : Measurable F := measurable_const.indicator
    e.val.open_source.measurableSet
  have hs (x : X) (hx : x ∉ (chartAt V a).source) : F x = 0 := by
    rw [he] at hx
    exact indicator_of_notMem hx _
  have ht : (extChartAt J a).target = univ := by
    rw [extChartAt_target,he,htarget,preimage_univ,univ_inter,ModelWithCorners.range_eq_univ]
  have ha : (∫⁻ x, F x ∂μ(hw)) = μ(hw) univ := by
    refine (lintegral_congr_ae (g := fun _ ↦ 1) ?_).trans (by simp)
    obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover (fun p : X ↦ (chartAt V p).source)
      (fun p ↦ (chartAt V p).open_source)
      (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_chart_source V x⟩)
    have hc := ae_all_iff.mpr (fun p : ↥s ↦ ae_chart_mem hw e htarget hdense p.val)
    filter_upwards [hc] with x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hs' (mem_univ x))
    obtain ⟨hp',hx'⟩ := mem_iUnion.mp hp
    exact indicator_of_mem (hx ⟨p,hp'⟩ hx') _
  rw [← ha,surface_chart_integral hw a F hF hs,ht,Measure.restrict_univ]
  apply lintegral_congr
  intro y
  have hh := (extChartAt J a).map_target (show y ∈ (extChartAt J a).target by rw [ht]; trivial)
  rw [extChartAt_source,he] at hh
  rw [show F _ = 1 from indicator_of_mem hh _,mul_one]

/-- Integral of the Hermitian determinant on the ordinary affine chart.
The factor four converts to the real volume in complex dimension two. -/
theorem surface_chart_volume (hw : IsKahler w) (e : Chart 2 X)
    (htarget : ∀ f : Chart 2 X, f.val.target = univ)
    (hdense : ∀ (f : Chart 2 X) (z : V), z 0 ≠ 0 → z 1 ≠ 0 → f.val.symm z ∈ e.val.source)
    (a : X) (hae : achart V a = e) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    kahlerMetricVolume hw =
      4 * ∫ y : E, (metricMatrix w e y.ofLp).det.re := by
  let b := (chartModelBasis E).map (euclideanModelEquiv 2).symm.toLinearEquiv
  let c := Real.sqrt (realGram b 1).det
  let f : E → ℝ := fun y ↦ (metricMatrix w e y.ofLp).det.re
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hs (y : E) :
      chartDensity (realMetric hw) a ((extChartAt J a).symm y) = c * f y := by
    let z := (euclideanModelEquiv 2).symm y
    have hz : z ∈ (chartAt V a).target := by
      change z ∈ (achart V a).val.target
      rw [htarget]
      trivial
    have hsymm : (extChartAt J a).symm y = (chartAt V a).symm z := rfl
    rw [hsymm,chartDensity,realMetric_chartGram hw a ((chartAt V a).map_target hz),
      (chartAt V a).right_inv hz,realGram_density b (metricMatrix_posDef hw (achart V a) hz),
      hae]
    rfl
  have hm : μ(hw) univ =
      ∫⁻ y, ENNReal.ofReal (f y) ∂((4 : ℝ≥0∞) • (volume : Measure E)) := by
    have hh : (4 : ℝ≥0∞) • (volume : Measure E) =
        ENNReal.ofReal c • (modelHaar («E» := E)) := surface_haar_normalization
    rw [surface_chart_mass hw e htarget hdense a hae, hh, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun y ↦ by rw [hs,ENNReal.ofReal_mul hc]
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    exact (metricMatrix_det_smooth hw e (z := y.ofLp)
      (by rw [htarget]; trivial)).continuousAt.comp (euclideanModelEquiv 2).symm.continuousAt
  have hf (y : E) : 0 ≤ f y :=
    (metricMatrix_det_pos hw e (z := y.ofLp) (by rw [htarget]; trivial)).le
  have hi : (∫ y, f y ∂((4 : ℝ≥0∞) • (volume : Measure E))) = 4 * ∫ y, f y := by
    rw [integral_smul_measure,smul_eq_mul]
    norm_num
  rw [kahlerMetricVolume,integral_const,smul_eq_mul,mul_one,measureReal_def,hm]
  refine Eq.trans ?_ hi
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hf) hcont.aestronglyMeasurable).symm

end KAWA
