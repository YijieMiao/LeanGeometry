module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From angular estimates to logarithmic integrability in a complex ball

For arbitrary finite-dimensional complex normed spaces, rotations around the center
preserve additive Haar measure restricted to the closed ball. Fubini then transfers
uniform angular estimates and almost-everywhere nonvanishing to the original function.
-/

public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory MeasureTheory.Measure

namespace KAWA.LocalRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rotation_mem_iff {a y : E} {R : ℝ} (θ : ℝ) :
    a + circleMap 0 1 θ • (y - a) ∈ closedBall a R ↔ y ∈ closedBall a R := by
  simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    norm_circleMap_zero, abs_one, one_mul]

/-- The normalization of Haar measure on a closed ball is unchanged under a
complex scalar of norm one. This holds for every norm, including the chart sup norm. -/
theorem measurePreserving_circleMap (a : E) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    MeasurePreserving (fun y ↦ a + circleMap 0 1 θ • (y - a))
      (μ.restrict (closedBall a R)) (μ.restrict (closedBall a R)) := by
  let := FiniteDimensional.proper ℂ E
  let c := circleMap 0 1 θ
  have hc : ‖c‖ = 1 := (norm_circleMap_zero 1 θ).trans abs_one
  let e := LinearEquiv.smulOfNeZero ℂ E c (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))
  have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  let K : PositiveCompacts E := ⟨⟨closedBall 0 R, isCompact_closedBall _ _⟩,
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR)⟩⟩
  have heK : e ⁻¹' (K : Set E) = (K : Set E) := by
    ext y
    change c • y ∈ closedBall (0 : E) R ↔ y ∈ closedBall (0 : E) R
    rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right, norm_smul, hc, one_mul]
  have hp : MeasurePreserving e μ μ := by
    refine ⟨hm, (addHaarMeasure_unique (μ.map e) K).trans ?_⟩
    rw [Measure.map_apply hm K.isCompact.measurableSet, heK]
    exact (addHaarMeasure_unique μ K).symm
  have hh : MeasurePreserving (fun y ↦ a + circleMap 0 1 θ • (y - a)) μ μ :=
    (measurePreserving_add_left μ a).comp (hp.comp (measurePreserving_sub_right μ a))
  have hpre : (fun y ↦ a + circleMap 0 1 θ • (y - a)) ⁻¹' closedBall a R = closedBall a R :=
    Set.ext fun _ ↦ rotation_mem_iff θ
  have hres := hh.restrict_preimage (measurableSet_closedBall (x := a) (ε := R))
  rwa [hpre] at hres

/-- Integrability and almost-everywhere nonvanishing from uniform full-circle estimates. -/
theorem ae_ne_zero_and_integrableOn_log_norm {a : E} {R : ℝ} (hR : 0 < R)
    {f : E → ℂ} (hf : ContinuousOn f (closedBall a R)) {C : ℝ}
    (h : ∀ y ∈ closedBall a R,
      let g := fun θ : ℝ ↦ f (a + circleMap 0 1 θ • (y - a))
      (∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), g θ ≠ 0) ∧
      IntegrableOn (fun θ ↦ Real.log ‖g θ‖) (Ioc 0 (2 * Real.pi)) ∧
      (∫ θ in Ioc 0 (2 * Real.pi), ‖Real.log ‖g θ‖‖) ≤ C) :
    (∀ᵐ y ∂μ.restrict (closedBall a R), f y ≠ 0) ∧
    IntegrableOn (fun y ↦ Real.log ‖f y‖) (closedBall a R) μ := by
  classical
  let := FiniteDimensional.proper ℂ E
  let s := closedBall a R
  let m := μ.restrict s
  let ν := volume.restrict (Ioc 0 (2 * Real.pi))
  have hs : MeasurableSet s := measurableSet_closedBall
  let F := s.piecewise f (fun _ ↦ 0)
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const hs
  let G (p : E × ℝ) := F (a + circleMap 0 1 p.2 • (p.1 - a))
  have hG : Measurable G := hF.comp
    (continuous_const.add (((continuous_circleMap _ _).comp continuous_snd).smul
      (continuous_fst.sub continuous_const))).measurable
  have heq (y : E) (hy : y ∈ s) (θ : ℝ) :
      G (y, θ) = f (a + circleMap 0 1 θ • (y - a)) :=
    piecewise_eq_of_mem _ _ _ ((rotation_mem_iff θ).mpr hy)
  have : IsFiniteMeasure m := ⟨by
    rw [show m = μ.restrict s from rfl, Measure.restrict_apply_univ]
    exact (isCompact_closedBall a R).measure_lt_top⟩
  have hmem : ∀ᵐ y ∂m, y ∈ s := ae_restrict_mem hs
  have ha : ∀ᵐ θ ∂ν, ∀ᵐ y ∂m, G (y, θ) ≠ 0 := by
    apply (ae_ae_comm (p := fun y θ ↦ G (y, θ) ≠ 0)
      (hG (measurableSet_singleton (0 : ℂ)).compl)).mp
    filter_upwards [hmem] with y hy
    simp_rw [heq y hy]
    exact (h y hy).1
  have hm : AEStronglyMeasurable (fun p ↦ Real.log ‖G p‖) (m.prod ν) :=
    hG.norm.log.aestronglyMeasurable
  have hi : Integrable (fun p ↦ Real.log ‖G p‖) (m.prod ν) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [hmem] with y hy
      simp_rw [heq y hy]
      exact (h y hy).2.1
    · apply (integrable_const C).mono' hm.norm.integral_prod_right'
      filter_upwards [hmem] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [heq y hy]
      exact (h y hy).2.2
  have : (ae ν).NeBot := ae_neBot.mpr (by
    unfold ν
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne')
  obtain ⟨θ, hθ, hiθ⟩ := (ha.and hi.prod_left_ae).exists
  have hp := measurePreserving_circleMap μ a hR θ
  have hn : ∀ᵐ y ∂m, F y ≠ 0 := by
    have hn' := (ae_map_iff hp.measurable.aemeasurable (p := fun y ↦ F y ≠ 0)
      (hF (measurableSet_singleton (0 : ℂ)).compl)).mpr hθ
    rwa [hp.map_eq] at hn'
  have hl : Integrable (fun y ↦ Real.log ‖F y‖) m :=
    (hp.integrable_comp hF.norm.log.aestronglyMeasurable).mp hiθ
  constructor
  · filter_upwards [hmem, hn] with y hy hny
    rwa [show F y = f y from piecewise_eq_of_mem _ _ _ hy] at hny
  · apply hl.congr
    filter_upwards [hmem] with y hy
    rw [show F y = f y from piecewise_eq_of_mem _ _ _ hy]

end KAWA.LocalRegularization
