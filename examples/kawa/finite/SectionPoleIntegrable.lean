module

public import SectionLogPole
public import LeanGeometry.Bridges.Kahler.VolumeRatio
import all SurfaceChartVolume
import all RuledRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrability of the explicit logarithmic barrier in the blowup example

Use the transverse complex coordinate in the incidence charts. The possible
logarithmic divergence is locally bounded by an inverse radius in real
dimension two. The chart density and smooth volume factors are harmless on
compact subsets. Real.log is given its Lean value on the exceptional curve,
which has measure zero for every smooth volume.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Filter Set MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "V" => (Fin 2 → ℂ)
local notation "J" => realEuclideanModel 2
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace Surface := borel Surface
private local instance : BorelSpace Surface := ⟨rfl⟩

private theorem log_norm_disk (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ Real.log ‖z‖) (ball (0 : ℂ) R) volume := by
  refine integrableOn_ball_of_norm_le_rpow (C := R^2 + 1) (α := 1)
    (by rw [Complex.finrank_real_complex]; decide)
    (by rw [Complex.finrank_real_complex]; norm_num) ?_ measurable_norm.log.aestronglyMeasurable
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  rw [Real.norm_eq_abs,Real.rpow_neg_one]
  by_cases h : z = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have ht : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  rw [← div_eq_mul_inv,le_div_iff₀ hp,show |Real.log ‖z‖| * ‖z‖ =
    |Real.log ‖z‖ * ‖z‖| by rw [abs_mul,abs_of_nonneg hp.le]]
  have hu := mul_le_mul_of_nonneg_right h₁ hp.le
  have hl := mul_le_mul_of_nonneg_right h₂ hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul] at hl
  apply abs_le.mpr
  constructor
  · linarith [sq_nonneg R]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (add_nonneg hp.le (hp.trans ht).le)]

private theorem log_fiber_compact {K : Set E} (hk : IsCompact K) :
    IntegrableOn (fun y : E ↦ Real.log ‖y 1‖) K volume := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let D := ball (0 : ℂ) (B + 1)
  have hm : MeasurableSet D := isOpen_ball.measurableSet
  have hi : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) D volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hj := (integrable_indicator_iff hm).mpr (log_norm_disk (B + 1))
  have hp := ((integrable_indicator_iff hm).mpr hi).mul_prod hj
  have hs : MeasurePreserving splitCoords.toMeasurableEquiv := splitCoords.measurePreserving
  have h := hs.integrable_comp_of_integrable
    ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ ℂ).integrable_comp_of_integrable hp)
  apply h.integrableOn.congr_fun _ hk.measurableSet
  intro y hy
  have hu (i : Fin 2) : y i ∈ D := by
    rw [show D = ball (0:ℂ) (B+1) from rfl,mem_ball,dist_zero_right]
    exact (PiLp.norm_apply_le y i).trans_lt ((hB y hy).trans_lt (lt_add_one B))
  change D.indicator (fun _ ↦ (1 : ℝ)) (y 0) *
    D.indicator (fun z ↦ Real.log ‖z‖) (y 1) = Real.log ‖y 1‖
  rw [indicator_of_mem (hu 0),indicator_of_mem (hu 1),one_mul]

private theorem fiber_ne_zero :
    ∀ᵐ y : E ∂volume, y.ofLp 1 ≠ 0 := by
  let p : E →ₗ[ℝ] ℂ := (LinearMap.proj 1).comp (euclideanModelEquiv 2).symm.toLinearEquiv.toLinearMap
  have hp : LinearMap.ker p ≠ ⊤ := by
    intro h
    have hm : (euclideanModelEquiv 2) (fun _ ↦ 1) ∈ LinearMap.ker p := h ▸ Submodule.mem_top
    change (1 : ℂ) = 0 at hm
    exact one_ne_zero hm
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_submodule volume (LinearMap.ker p) hp

private theorem pole_chart_integrable (s : ℝ) (e : Chart 2 Surface)
    {K : Set E} (hk : IsCompact K) :
    IntegrableOn (fun y : E ↦ Real.log (poleWeight s (e.val.symm y.ofLp))) K volume := by
  obtain ⟨i,j,rfl⟩ := chart_cases e
  have hB : Continuous (fun y : E ↦ Real.log (baseD y.ofLp)) :=
    continuous_iff_continuousAt.mpr fun y ↦ (log_baseD_smooth y.ofLp).continuousAt.comp
      (euclideanModelEquiv 2).symm.continuousAt
  have hG : Continuous (fun y : E ↦ Real.log (ambientD j y.ofLp)) :=
    continuous_iff_continuousAt.mpr fun y ↦ (log_ambientD_smooth j y.ofLp).continuousAt.comp
      (euclideanModelEquiv 2).symm.continuousAt
  have hA : IntegrableOn (fun y : E ↦ Real.log ‖point false j y.ofLp 0‖) K volume := by
    cases j
    · exact log_fiber_compact hk
    · simp [point]
  have h := (((hA.const_mul (2:ℝ)).add (hB.continuousOn.integrableOn_compact hk)).sub
    (hG.continuousOn.integrableOn_compact hk)).const_mul s
  apply h.congr
  filter_upwards [ae_restrict_of_ae fiber_ne_zero] with y hy
  have hp : 0 < ‖point false j y.ofLp 0‖ ^ 2 := by
    cases j
    · exact pow_pos (norm_pos_iff.mpr hy) _
    simp [point]
  have hb := mul_pos hp (baseD_pos y.ofLp)
  rw [poleWeight,divisorRatio_chart, Real.log_rpow (div_pos hb (ambientD_pos j _)),
    Real.log_div hb.ne' (ambientD_pos j _).ne',Real.log_mul hp.ne' (baseD_pos _).ne',
    Real.log_pow,Nat.cast_ofNat]
  rfl

variable {p : ↥(closedForms 2 Surface)}
local notation "μ(" h ")" => riemannianVolumeMeasure J Surface (realMetric h)

private theorem weighted_chart (hp : IsKahler p) (a : Surface)
    (F : Surface → ℝ≥0∞) (hF : Measurable F) (hs : ∀ x, x ∉ (chartAt V a).source → F x = 0) :
    let e := achart V a
    (∫⁻ x, F x ∂μ(hp)) =
      4 * ∫⁻ y : E, ENNReal.ofReal (metricMatrix p e y.ofLp).det.re * F (e.val.symm y.ofLp) := by
  intro e
  let B := (chartModelBasis E).map (euclideanModelEquiv 2).symm.toLinearEquiv
  let c := Real.sqrt (realGram B 1).det
  let f : E → ℝ := fun y ↦ (metricMatrix p e y.ofLp).det.re
  have hsym (y : E) :
      chartDensity (realMetric hp) a ((extChartAt J a).symm y) = c * f y := by
    let z := (euclideanModelEquiv 2).symm y
    have hz : z ∈ (chartAt V a).target := by
      change z ∈ e.val.target
      rw [target_eq]
      trivial
    have hsymm : (extChartAt J a).symm y = (chartAt V a).symm z := rfl
    rw [hsymm,chartDensity,realMetric_chartGram hp a ((chartAt V a).map_target hz),
      (chartAt V a).right_inv hz,realGram_density B (metricMatrix_posDef hp (achart V a) hz)]
    rfl
  have ht : (extChartAt J a).target = univ := by
    rw [extChartAt_target,show (chartAt V a).target = univ from target_eq e,
      preimage_univ,univ_inter,ModelWithCorners.range_eq_univ]
  have hh : (4 : ℝ≥0∞) • (volume : Measure E) =
      ENNReal.ofReal c • (modelHaar («E» := E)) := surface_haar_normalization
  rw [surface_chart_integral hp a F hF hs, ht,Measure.restrict_univ,← smul_eq_mul,
    ← lintegral_smul_measure,hh,lintegral_smul_measure,smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [hsym,ENNReal.ofReal_mul (show 0 ≤ c from Real.sqrt_nonneg _),mul_assoc]
  rfl

private theorem pole_log_local {s : ℝ} (hs : 0 < s) (hp : IsKahler p) :
    LocallyIntegrable (Real.log ∘ poleWeight s) μ(hp) := by
  intro a
  let e := achart V a
  let L := euclideanModelEquiv 2
  let r := ‖L (e.val a)‖ + 1
  let K := closedBall (0 : E) r
  let W := e.val.source ∩ (L ∘ e.val) ⁻¹' K
  have hc : ContinuousOn (L ∘ e.val) e.val.source :=
    L.continuous.comp_continuousOn e.val.continuousOn
  have hW : MeasurableSet W := by
    have ho := hc.isOpen_inter_preimage e.val.open_source
      (show IsClosed K from isClosed_closedBall).isOpen_compl
    have he : W = e.val.source \ (e.val.source ∩ (L ∘ e.val) ⁻¹' Kᶜ) := by
      ext x
      simp only [W,mem_inter_iff,Set.mem_sdiff,mem_preimage,Set.mem_compl_iff]
      tauto
    rw [he]
    exact e.val.open_source.measurableSet.diff ho.measurableSet
  have ha : a ∈ e.val.source := mem_chart_source _ _
  have hn : W ∈ 𝓝 a := by
    refine inter_mem (e.val.open_source.mem_nhds ha) ((hc.continuousAt
      (e.val.open_source.mem_nhds ha)).preimage_mem_nhds (closedBall_mem_nhds_of_mem ?_))
    rw [mem_ball,dist_zero_right]
    exact lt_add_one _
  let F := Real.log ∘ poleWeight s
  have hF : Measurable F := (poleWeight_continuous hs).measurable.log
  refine ⟨W,hn,(integrable_indicator_iff hW).mp ?_⟩
  have hi := hF.indicator hW
  refine ⟨hi.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hz (x : Surface) (hx : x ∉ (chartAt V a).source) : ENNReal.ofReal ‖W.indicator F x‖ = 0 := by
    rw [indicator_of_notMem (show x ∉ W from fun h ↦ hx h.1) _,norm_zero,ENNReal.ofReal_zero]
  change (∫⁻ x, ENNReal.ofReal ‖W.indicator F x‖ ∂μ(hp)) < (⊤ : ℝ≥0∞)
  rw [weighted_chart hp a (fun x ↦ ENNReal.ofReal ‖W.indicator F x‖)
    (ENNReal.measurable_ofReal.comp hi.norm) hz]
  refine ENNReal.mul_lt_top (by norm_num) ?_
  let D := fun y : E ↦ (metricMatrix p e y.ofLp).det.re
  have hD : Continuous D := continuous_iff_continuousAt.mpr fun y ↦
    (metricMatrix_det_smooth hp e (z := y.ofLp) (by rw [target_eq]; trivial)).continuousAt.comp
      L.symm.continuousAt
  let g := fun y : E ↦ D y * F (e.val.symm y.ofLp)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hg : IntegrableOn g K volume := IntegrableOn.continuousOn_mul hD.continuousOn
    (pole_chart_integrable s e hk) hk
  have hint := (integrable_indicator_iff hk.measurableSet).mpr hg
  refine lt_of_eq_of_lt (lintegral_congr ?_) ((hasFiniteIntegral_iff_norm _).mp hint.hasFiniteIntegral)
  intro y
  have hy : y.ofLp ∈ e.val.target := by rw [target_eq]; trivial
  have hiff : e.val.symm y.ofLp ∈ W ↔ y ∈ K := by
    change (_ ∧ L (e.val (e.val.symm y.ofLp)) ∈ K) ↔ _
    rw [e.val.right_inv hy,and_iff_right (e.val.map_target hy)]
    rfl
  by_cases h : y ∈ K
  · rw [indicator_of_mem (hiff.mpr h),indicator_of_mem h]
    unfold g
    rw [norm_mul, Real.norm_eq_abs (D _),abs_of_pos (show 0 < D y from metricMatrix_det_pos hp e hy),
      ENNReal.ofReal_mul (show 0 ≤ D y from (metricMatrix_det_pos hp e hy).le)]
  rw [indicator_of_notMem (mt hiff.mp h),indicator_of_notMem h,norm_zero,
    ENNReal.ofReal_zero,mul_zero]

/-- The real-valued logarithm represents the singular potential almost everywhere,
since its exceptional set has zero mass for each smooth positive volume. -/
theorem poleWeight_ae_pos (hp : IsKahler p) (Ω : PositiveVolume 2 Surface)
    {s : ℝ} (hs : 0 < s) : ∀ᵐ x ∂positiveVolumeMeasure hp Ω, 0 < poleWeight s x := by
  let e := chart false true
  have hd (f : Chart 2 Surface) (z : V) (h₀ : z 0 ≠ 0) (h₁ : z 1 ≠ 0) :
      f.val.symm z ∈ e.val.source := by
    obtain ⟨i,j,rfl⟩ := chart_cases f
    unfold e
    rw [overlap]
    cases i <;> cases j <;> simp [direction,point,baseSlot,slot,h₀,h₁]
  obtain ⟨J₀,hcov⟩ := isCompact_univ.elim_finite_subcover (fun x : Surface ↦ (chartAt V x).source)
    (fun x ↦ (chartAt V x).open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_chart_source V x⟩)
  have hc := ae_all_iff.mpr (fun x : ↥J₀ ↦ ae_chart_mem hp e target_eq hd x.val)
  unfold positiveVolumeMeasure
  apply (withDensity_absolutelyContinuous μ(hp) _).ae_le
  filter_upwards [hc] with x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hcov (mem_univ x))
  obtain ⟨hz',h⟩ := mem_iUnion.mp hz
  have he : x ∈ e.val.source := hx ⟨z,hz'⟩ h
  rw [poleWeight_pos_iff hs,← divisorRatio_zero_iff,← e.val.left_inv he,divisorRatio_chart]
  exact (div_pos (mul_pos
    (show 0 < ‖point false true (e.val x) 0‖ ^ 2 by simp [point]) (baseD_pos _))
    (ambientD_pos _ _)).ne'

/-- Global L¹ for the explicit logarithmic barrier, relative to arbitrary smooth
positive volume, from the local coordinate estimates and compactness. -/
theorem poleWeight_log_integrable (hp : IsKahler p) (Ω : PositiveVolume 2 Surface)
    {s : ℝ} (hs : 0 < s) : Integrable (Real.log ∘ poleWeight s) (positiveVolumeMeasure hp Ω) := by
  have hi : Integrable (Real.log ∘ poleWeight s) μ(hp) :=
    integrableOn_univ.mp ((locallyIntegrable_iff.mp (pole_log_local hs hp)) univ isCompact_univ)
  let D := fun x ↦ ((Nat.factorial 2 : ℕ) : ℝ) *
    Real.exp (volumeLogRatio Ω (kahlerVolume p hp) x)
  have hd : Continuous D := continuous_const.mul
    (volumeLogRatio Ω (kahlerVolume p hp)).contMDiff.continuous.rexp
  have hn (x : Surface) : 0 ≤ D x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  change Integrable _ (μ(hp).withDensity (fun x ↦ ENNReal.ofReal (D x)))
  rw [integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (D x)) (ENNReal.measurable_ofReal.comp hd.measurable)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]
  exact integrableOn_univ.mp (hi.integrableOn.mul_continuousOn hd.continuousOn isCompact_univ)

end KAWA.Ruled
