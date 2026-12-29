module

public import SectionNoncollapse
public import LeanGeometry.KahlerRicciFlow.FiniteTime

/-! # Finite time volume collapse forces singularities everywhere

KAWA §4.5, p. 36. A direct argument from the volume evolution avoids a
description of the null locus. On any nonempty open set where the scalar
curvature has a uniform upper bound, the evolving measure dominates a
positive multiple of the initial measure.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

private theorem det_ratio_of_kahlerLog (hb : IsKahler b) {a : ↥(closedForms n X)}
    (ha : IsKahler a) (x : X) :
    relativeDet hb a x = Real.exp (kahlerLog a (kahlerVolume b hb) x) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have he := kahlerVolume_log_ratio ha hb e hz
  rw [e.val.left_inv hx] at he
  rw [kahlerLog_eq ha,he,relativeDet_chart hb a e hx,Real.exp_log
    (div_pos (metricMatrix_det_pos ha e hz) (metricMatrix_det_pos hb e hz))]

/-- An upper scalar bound on just one nonempty open subset yields a positive
lower bound for the total volume, uniform over flows with the same initial
metric, horizon, open set and scalar bound. -/
theorem volume_lower_of_local_scalar_upper (hb : IsKahler b) (hT : 0 < T)
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      (∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ U, scalarCurvature (w t) (hw.2.2.choose t ht) x ≤ A) →
      ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t := by
  let : IsFiniteMeasure μ(hb) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : (μ(hb)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hU := ENNReal.toReal_pos (ho.measure_pos μ(hb) hu).ne' (measure_ne_top _ _)
  let Ω := kahlerVolume b hb
  obtain ⟨B,_,hB⟩ := local_potential_speed_of_scalar_upper hb Ω hT A
  refine ⟨((μ(hb)).real U * Real.exp (-B))⁻¹,
    inv_pos.mpr (mul_pos hU (Real.exp_pos _)),?_⟩
  intro w hw hA t ht
  have hk := hw.2.2.choose t ht
  have hi : Integrable (relativeDet hb (w t)) μ(hb) :=
    (continuous_relativeDet hb _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [inv_inv,flowVol,topPowerIntegral,mul_div_cancel_left₀ _ (factorial_pos_real n).ne']
  have he : (∫ x, U.indicator (fun _ ↦ Real.exp (-B)) x ∂μ(hb)) =
      (μ(hb)).real U * Real.exp (-B) := by
    rw [integral_indicator ho.measurableSet,setIntegral_const,smul_eq_mul]
  rw [← he]
  apply integral_mono ((integrable_const _).indicator ho.measurableSet) hi
  intro x
  rw [det_ratio_of_kahlerLog hb hk]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    have h := hB w hw U (fun y hy s hs ↦ hA s hs y hy) t ht x hx
    rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin
      (uniqueDiffOn_Ico 0 T t ht)] at h
    exact Real.exp_le_exp.mpr (abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans h)).1
  rw [indicator_of_notMem hx]
  exact (Real.exp_pos _).le

/-- At a collapsed finite endpoint every space-time neighborhood, even
restricted to a left time tail, sees arbitrarily large scalar curvature. -/
theorem collapsed_scalar_unbounded_near (hb : IsKahler b) (hT : 0 < T)
    (hw : IsKahlerRicciFlow b w T)
    (hvol : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) :
    ∀ x : X, ∀ U ∈ 𝓝 x, ∀ s < T, ∀ A : ℝ, ∃ (t : ℝ) (ht : t ∈ Ico 0 T),
      s < t ∧ ∃ y ∈ U, A < scalarCurvature (w t) (hw.2.2.choose t ht) y := by
  intro x U hU s hs A
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨R,hc,hR,_⟩ := hw.scalar_heat
  have hsub : Icc (0 : ℝ) s ⊆ Ico 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hs⟩
  obtain ⟨B,hB⟩ := (isCompact_univ.prod isCompact_Icc).bddAbove_image
    (hc.mono (prod_mono_right hsub))
  obtain ⟨C,hC,h⟩ := volume_lower_of_local_scalar_upper hb hT ho ⟨x,hx⟩ (max A B)
  by_contra! hu
  refine hvol ⟨C,hC,h w hw ?_⟩
  intro t ht y hy
  rcases lt_or_ge s t with hst | hts
  · exact (hu t ht hst y (hW hy)).trans (le_max_left _ _)
  rw [← hR t ht y]
  exact (hB (mem_image_of_mem R (show (y,t) ∈ univ ×ˢ Icc (0 : ℝ) s from
    ⟨mem_univ _,ht.1,hts⟩))).trans (le_max_right _ _)

/-- The singularity set fills the manifold at a finite volume collapse.
This direction does not require any theorem identifying a null locus. -/
theorem singularitySet_eq_univ_of_collapse (hb : IsKahler b) (hT : 0 < T)
    (hw : IsKahlerRicciFlow b w T)
    (hvol : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) :
    singularitySet w T = univ := by
  apply eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨U,hx,ho,C,_,hc⟩ := scalar_bound_of_notMem_singularitySet hw hx
  obtain ⟨t,ht,_,y,hy,h⟩ := collapsed_scalar_unbounded_near hb hT hw hvol x U
    (ho.mem_nhds hx) 0 hT C
  exact h.not_ge ((le_abs_self _).trans (hc t ht y hy))

/-- KAWA §4.5, first paragraph. The top power vanishes for every smooth
representative of the limiting class and the volume tends to zero. -/
theorem collapsed_finite_time (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T))
    (hvol : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) :
    let c := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    IsNef n X c ∧ ¬ IsNefAndBig hb c ∧
      (∀ α : ↥(closedForms n X), classOf n X α = c → topPowerIntegral hb α = 0) ∧
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) ∧ singularitySet w T = univ := by
  obtain ⟨_,hn,_,hl,_,hbig,hzero,he⟩ := noncollapse_at_finite_time hb hw
  have hT := ENNReal.ofReal_pos.mp hw.1
  have hz := hzero.mp hvol
  refine ⟨hn,mt hbig.mpr hvol,fun α hα ↦ (he α hα).trans hz,?_,
    singularitySet_eq_univ_of_collapse hb hT (hw.2.1 T hT le_rfl) hvol⟩
  rwa [hz,zero_div] at hl

/-- The negation of the lower bound on the whole interval is equivalent
to the vanishing-volume limit, as used in Examples 3.12, 3.15 and 3.16. -/
theorem collapsed_iff_volume_tendsto_zero (hb : IsKahler b)
    (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ↔
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0) := by
  refine ⟨fun h ↦ (collapsed_finite_time hb hw h).2.2.2.1,?_⟩
  rintro h ⟨C,hC,h⟩
  have ht := ENNReal.ofReal_pos.mp hw.1
  apply (inv_pos.mpr hC).not_ge
  apply ge_of_tendsto ‹Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 0)›
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with t h₁ h₂
  exact h t ⟨le_of_lt h₂,h₁⟩

end KAWA
