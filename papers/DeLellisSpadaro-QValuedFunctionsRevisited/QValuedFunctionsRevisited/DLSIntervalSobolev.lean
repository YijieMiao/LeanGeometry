module

public import QValuedFunctionsRevisited.DLSWeakInterval
public import QValuedFunctionsRevisited.DLSIntervalSelection
public import QValuedFunctionsRevisited.DistanceProbes
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! # Interval representatives from distributional distance probes -/

public section
noncomputable section
namespace BoundaryMinimizers
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : ℕ}

/-- DLS Definition 0.5 on an interval, expressed using its ordinary real
coordinate. Derivatives of the scalar distance probes are distributional. -/
@[expose] def IsIntervalSobolevBound (a b : ℝ) (p : ℝ≥0∞) (f : ℝ → Sym E Q) (B : ℝ → ℝ) : Prop :=
  MemLp B p (volume.restrict (Icc a b)) ∧ 0 ≤ᵐ[volume.restrict (Icc a b)] B ∧
  ∀ T, MemLp (fun x => matchingDist (f x) T) p (volume.restrict (Icc a b)) ∧
    ∃ d : ℝ → ℝ, MemLp d p (volume.restrict (Icc a b)) ∧
      HasWeakIntervalDeriv (fun x => matchingDist (f x) T) d a b ∧
      ∀ᵐ x ∂volume.restrict (Icc a b), |d x| ≤ B x

private theorem primitive_dist_bound {a b : ℝ} (hab : a ≤ b) {d B : ℝ → ℝ}
    (hd : IntervalIntegrable d volume a b) (hB : IntervalIntegrable B volume a b)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), |d x| ≤ B x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (∫ t in a..x, d t) (∫ t in a..y, d t) ≤ dist (∫ t in a..x, B t) (∫ t in a..y, B t) := by
  wlog hxy : x ≤ y
  · simpa only [dist_comm] using this hab hd hB h hy hx (le_of_not_ge hxy)
  have hsub : uIcc x y ⊆ uIcc a b := uIcc_subset_uIcc (uIcc_of_le hab ▸ hx) (uIcc_of_le hab ▸ hy)
  have hsub' : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hax : uIcc a x ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx)
  have hay : uIcc a y ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hy)
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm,abs_sub_comm (∫ t in a..x, B t),
    intervalIntegral.integral_interval_sub_left (hd.mono_set hay) (hd.mono_set hax),
    intervalIntegral.integral_interval_sub_left (hB.mono_set hay) (hB.mono_set hax)]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans (le_trans ?_ (le_abs_self _))
  exact intervalIntegral.integral_mono_ae_restrict hxy (hd.mono_set hsub).abs (hB.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub' h)

private theorem dense_Icc_of_ae {a b : ℝ} (hab : a < b) {good : ℝ → Prop}
    (hae : ∀ᵐ x ∂volume.restrict (Icc a b), good x) :
    Dense {x : Icc a b | good x} := by
  apply Subtype.dense_iff.mpr
  have hD := Measure.dense_of_ae (μ := volume) ((ae_restrict_iff' measurableSet_Icc).mp hae)
  have hdense := hD.open_subset_closure_inter (isOpen_Ioo (a := a) (b := b))
  have hsub : Ioo a b ∩ {x | x ∈ Icc a b → good x} ⊆ Subtype.val '' {x : Icc a b | good x} := by
    rintro x ⟨hx,h⟩
    exact ⟨⟨x, ⟨hx.1.le,hx.2.le⟩⟩,h ⟨hx.1.le,hx.2.le⟩,rfl⟩
  exact (closure_Ioo hab.ne).symm.subset.trans (closure_minimal (hdense.trans (closure_mono hsub)) isClosed_closure)

/-- The exceptional sets of the weak scalar probes can be removed
simultaneously. The recovered path has the integral bound at both endpoints
and throughout the interval. -/
theorem IsIntervalSobolevBound.exists_representative {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℝ → Sym E Q} {B : ℝ → ℝ} (h : IsIntervalSobolevBound a b p f B) :
    ∃ F : ℝ → Sym E Q, f =ᵐ[volume.restrict (Icc a b)] F ∧
      ContinuousOn F (Icc a b) ∧ AbsolutelyContinuousOnInterval F a b ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → matchingDist (F x) (F y) ≤ ∫ t in x..y, B t := by
  classical
  have : Nonempty (Sym E Q) := ⟨f a⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  let μ := volume.restrict (Icc a b)
  have integrable {v : ℝ → ℝ} (hv : MemLp v p μ) : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (hv.integrable hp)
  have hBi := integrable h.1
  let V (x : ℝ) := ∫ t in a..x, B t
  have hac := hBi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  obtain ⟨_,hpos,hprobe⟩ := h
  choose d hd hdw hdb using (fun i : ℕ => (hprobe (T i)).2)
  choose c hc using (fun i : ℕ => (hdw i).eq_const_add_integral hab.le (integrable (hprobe _).1) (integrable (hd i)))
  let good (x : ℝ) := ∀ i, matchingDist (f x) (T i) = c i + ∫ t in a..x, d i t
  have hae : ∀ᵐ x ∂μ, good x := ae_all_iff.mpr hc
  let I := Icc a b
  let S : Set I := {x | good x}
  have hS : Dense S := dense_Icc_of_ae hab hae
  have huv : UniformContinuous (fun x : I => V x) := uniformContinuousOn_iff_restrict.mp
    (uIcc_of_le hab.le ▸ hac.uniformContinuousOn)
  obtain ⟨F₀,⟨he,hbound⟩,_⟩ := existsUnique_probe_extension hS (fun x : S => f x.val.val) T hT huv
    (fun x y i => by
      rw [x.prop i,y.prop i,add_sub_add_left_eq_sub]
      exact primitive_dist_bound hab.le (integrable (hd i)) hBi (hdb i) x.val.prop y.val.prop)
  let F (x : ℝ) := if hx : x ∈ I then F₀ ⟨x,hx⟩ else f x
  have hF {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : dist (F x) (F y) ≤ dist (V x) (V y) := by
    change matchingDist (F x) (F y) ≤ _
    simpa [F,hx,hy] using hbound ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨F,?_,?_,?_,?_⟩
  · filter_upwards [hae,ae_restrict_mem measurableSet_Icc] with x hx hI
    have hx' : x ∈ I := hI
    simpa [F,hx'] using (he ⟨⟨x,hI⟩,hx⟩).symm
  · apply UniformContinuousOn.continuousOn
    rw [Metric.uniformContinuousOn_iff]
    have hu : UniformContinuousOn V (Icc a b) := uIcc_of_le hab.le ▸ hac.uniformContinuousOn
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    exact ⟨δ,hδ,fun x hx y hy hxy => (hF hx hy).trans_lt (hh x hx y hy hxy)⟩
  · rw [absolutelyContinuousOnInterval_iff] at hac ⊢
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := hac ε hε
    refine ⟨δ,hδ,fun P hP hlen => (Finset.sum_le_sum (fun i hi => ?_)).trans_lt (hδ' _ hP hlen)⟩
    obtain ⟨hx,hy⟩ := hP.1 i hi
    rw [uIcc_of_le hab.le] at hx hy
    exact hF hx hy
  · intro x hx y hy hxy
    have hb := hF hx hy
    have hAx : uIcc a x ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ hx)
    have hAy : uIcc a y ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ hy)
    have hBxy := intervalIntegral.integral_nonneg_of_ae_restrict hxy
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 hy.2) hpos)
    rw [Real.dist_eq,abs_sub_comm,show V y - V x = ∫ t in x..y, B t from
      intervalIntegral.integral_interval_sub_left (hBi.mono_set hAy) (hBi.mono_set hAx),abs_of_nonneg hBxy] at hb
    exact hb

private theorem interval_integral_holder {a b x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ → ℝ} (hB : MemLp B p (volume.restrict (Icc a b))) :
    (∫ t in x..y, B t) ≤ (eLpNorm B p (volume.restrict (Icc a b))).toReal *
      (y-x) ^ (1 - 1 / p.toReal) := by
  let ν := volume.restrict (Ioc x y)
  have sub : Ioc x y ⊆ Icc a b := fun t ht => ⟨hx.trans ht.1.le,ht.2.trans hy⟩
  have hm : ν ≤ volume.restrict (Icc a b) := Measure.restrict_mono sub le_rfl
  have hμ : MemLp B p ν := hB.mono_measure hm
  have he : 0 ≤ 1 - 1 / p.toReal := by
    by_cases ht : p = ⊤
    · simp [ht]
    · have hp' : (1:ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
      simpa only [one_div,sub_nonneg] using inv_le_one_of_one_le₀ hp'
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hμ.aestronglyMeasurable
  simp only [ENNReal.toReal_one,div_one] at hLp
  have hvol : ν univ = ENNReal.ofReal (y-x) := by simp [ν,Real.volume_Ioc]
  rw [hvol] at hLp
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top hB.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top))
    (hLp.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure B hm) bot_le))
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),
    eLpNorm_one_eq_lintegral_eNorm hμ.aestronglyMeasurable,← integral_norm_eq_lintegral_eNorm hμ.aestronglyMeasurable] at hbound
  rw [intervalIntegral.integral_of_le hxy]
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm (μ := ν) B).trans hbound)

/-- The absolutely continuous representative is unique at every point of the
closed interval, so both endpoint values are determined by the Sobolev class. -/
theorem eqOn_Icc_of_continuousOn_ae_eq {Y : Type*} [MetricSpace Y] {a b : ℝ}
    (hab : a < b) {F G : ℝ → Y} (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (h : F =ᵐ[volume.restrict (Icc a b)] G) : EqOn F G (Icc a b) := by
  have hD := dense_Icc_of_ae hab h
  intro x hx
  exact hD.denseRange_val.induction_on (p := fun t : Icc a b => F t = G t) ⟨x,hx⟩
    (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hF) (continuousOn_iff_continuous_domRestrict.mp hG))
    (fun z => z.prop)

/-- All claims of DLS Proposition 1.2, from its weak scalar distance tests.
The selected sheets extend to the two traces, and their joint speed equals
the limit of the distance quotients of the continuous representative. -/
theorem dls_interval_sobolev_selection {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → Sym E Q} {B : ℝ → ℝ} (h : IsIntervalSobolevBound a b p f B) :
    ∃ (F : ℝ → Sym E Q) (g : ℝ → Fin Q → E),
      f =ᵐ[volume.restrict (Icc a b)] F ∧ ContinuousOn F (Icc a b) ∧ AbsolutelyContinuousOnInterval F a b ∧
      (∀ H, ContinuousOn H (Icc a b) → f =ᵐ[volume.restrict (Icc a b)] H → EqOn F H (Icc a b)) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (F x) (F y) ≤
        (eLpNorm B p (volume.restrict (Icc a b))).toReal * |x-y|^(1 - 1 / p.toReal)) ∧
      (∀ t, (List.ofFn (g t) : Multiset E) = (F t).val) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b ∧
        MemLp (fun t => g t i) p (volume.restrict (Icc a b)) ∧
        MemLp (deriv (fun t => g t i)) p (volume.restrict (Icc a b))) ∧
      ∀ᵐ x ∂volume.restrict (Icc a b),
        (∀ i, DifferentiableAt ℝ (fun t => g t i) x) ∧
        (∀ i, ‖deriv (fun t => g t i) x‖ ≤ B x) ∧
        Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2) ≤ B x ∧
        Tendsto (fun y => matchingDist (F y) (F x) / |y-x|) (𝓝[≠] x)
          (𝓝 (Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2))) := by
  obtain ⟨F,hF,hct,hac,hbound⟩ := h.exists_representative hab hp
  obtain ⟨g,hg,hgac,hLp,hspeed⟩ := sobolev_selection_of_integral_bound (f := F) (B := B) hab.le hp h.1 hbound
  refine ⟨F,g,hF,hct,hac,fun H hH he => eqOn_Icc_of_continuousOn_ae_eq (F := F) (G := H) hab hct hH (hF.symm.trans he),
    ?_,hg,fun i => ⟨hgac i,?_,hLp i⟩,hspeed⟩
  · have ordered (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
        matchingDist (F x) (F y) ≤ (eLpNorm B p (volume.restrict (Icc a b))).toReal * (y-x)^(1-1/p.toReal) := (hbound x hx y hy hxy).trans
      (interval_integral_holder hx.1 hxy hy.2 hp h.1)
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact ordered x hx y hy hxy
    · rw [matchingDist_comm,abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact ordered y hy x hx hyx
  · have hc : ContinuousOn (fun t => g t i) (Icc a b) := uIcc_of_le hab.le ▸ (hgac i).continuousOn
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc.norm
    refine MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hC (mem_image_of_mem _ hx)

/-- The magnitude |Df| in DLS Definition 0.5 for an interval. -/
@[expose] def IsLeastIntervalSobolevBound (a b : ℝ) (p : ℝ≥0∞) (f : ℝ → Sym E Q) (B : ℝ → ℝ) : Prop :=
  IsIntervalSobolevBound a b p f B ∧
    ∀ D, IsIntervalSobolevBound a b p f D → B ≤ᵐ[volume.restrict (Icc a b)] D

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem IsLeastIntervalSobolevBound.ae_eq {a b : ℝ} {p : ℝ≥0∞} {f : ℝ → Sym E Q} {B D : ℝ → ℝ}
    (hB : IsLeastIntervalSobolevBound a b p f B) (hD : IsLeastIntervalSobolevBound a b p f D) :
    B =ᵐ[volume.restrict (Icc a b)] D := (hB.2 _ hD.1).antisymm (hD.2 _ hB.1)

private theorem ae_interior_Icc (a b : ℝ) :
    ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  exact ae_restrict_mem measurableSet_Ioo

/-- The Euclidean product speed of the interval selection is itself the least
common weak upper bound. The assertion includes p = 1 and p = ∞. -/
theorem dls_interval_least_derivative {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → Sym E Q} {B : ℝ → ℝ} (h : IsIntervalSobolevBound a b p f B) :
    ∃ (F : ℝ → Sym E Q) (g : ℝ → Fin Q → E), f =ᵐ[volume.restrict (Icc a b)] F ∧
      (∀ t, (List.ofFn (g t) : Multiset E) = (F t).val) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b ∧
        MemLp (fun t => g t i) p (volume.restrict (Icc a b)) ∧
        MemLp (deriv (fun t => g t i)) p (volume.restrict (Icc a b))) ∧
      IsLeastIntervalSobolevBound a b p f (fun x => Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2)) := by
  obtain ⟨F,g,hF,hct,_,hu,_,hg,hgac,hs⟩ := dls_interval_sobolev_selection hab hp h
  let S (x : ℝ) := Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2)
  let μ := volume.restrict (Icc a b)
  have hm : AEStronglyMeasurable S μ := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable _)
    exact Finset.univ.aestronglyMeasurable_fun_sum fun i _ => (hgac i).2.2.aestronglyMeasurable.norm.pow 2
  have hn : ∀ x, 0 ≤ S x := fun x => Real.sqrt_nonneg _
  have hLp : MemLp S p μ := h.1.mono' hm <| hs.mono fun x hx => by
    simpa only [Real.norm_of_nonneg (hn x)] using hx.2.2.1
  have integrable {v : ℝ → ℝ} (hv : MemLp v p μ) : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (hv.integrable hp)
  refine ⟨F,g,hF,hg,hgac,⟨hLp,.of_forall hn,fun T => ?_⟩,fun D hD => ?_⟩
  · obtain ⟨hprobe,d,hd,hw,_⟩ := h.2.2 T
    refine ⟨hprobe,d,hd,hw,?_⟩
    obtain ⟨c,hc⟩ := hw.eq_const_add_integral hab.le (integrable hprobe) (integrable hd)
    let U (x : ℝ) := c + ∫ t in a..x, d t
    have hPU : (fun x => matchingDist (F x) T) =ᵐ[μ] U := by
      filter_upwards [hF,hc] with x hx ht
      exact (congrArg (fun v => matchingDist v T) hx.symm).trans ht
    have hPU' : EqOn (fun x => matchingDist (F x) T) U (Icc a b) :=
      eqOn_Icc_of_continuousOn_ae_eq hab ((LipschitzWith.dist_left T).continuous.comp_continuousOn hct) (continuousOn_const.add
        (uIcc_of_le hab.le ▸ ((integrable hd).absolutelyContinuousOnInterval_intervalIntegral
          (c := a) left_mem_uIcc).continuousOn)) hPU
    have hd' := (ae_restrict_iff' measurableSet_Icc).mpr
      ((integrable hd).ae_hasDerivAt_integral.mono (fun x hx (hm : x ∈ Icc a b) =>
        hx (uIcc_of_le hab.le ▸ hm) a left_mem_uIcc))
    filter_upwards [hs,hd',ae_interior_Icc a b] with x hsx hdx hx
    have hnear := Icc_mem_nhds hx.1 hx.2
    have hder : HasDerivAt (fun y => matchingDist (F y) T) (d x) x :=
      (hdx.const_add c).congr_of_eventuallyEq (mem_of_superset hnear hPU')
    have hlim := hder.tendsto_slope.norm
    refine le_of_tendsto_of_tendsto hlim hsx.2.2.2 (Eventually.of_forall fun y => ?_)
    simp only [slope_fun_def_field,Real.norm_eq_abs,abs_div]
    exact div_le_div_of_nonneg_right (dist_dist_dist_le_left (F y) (F x) T) (abs_nonneg _)
  · obtain ⟨F',g',he',hc',_,_,_,_,_,h'⟩ := dls_interval_sobolev_selection hab hp hD
    have eq := hu F' hc' he'
    filter_upwards [hs,h',ae_interior_Icc a b] with x hx hy hxI
    have hnear : Icc a b ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxI.1 hxI.2)
    have hlim := hy.2.2.2.congr' (f₂ := fun y => matchingDist (F y) (F x) / |y-x|) (by
      filter_upwards [hnear] with y hyI
      rw [eq hyI,eq (Ioo_subset_Icc_self hxI)])
    exact (tendsto_nhds_unique hx.2.2.2 hlim).le.trans hy.2.2.1

/-- Any representative of the least derivative |Df| agrees a.e. with the
product speed of a Sobolev selection. In particular this specializes directly
to p = 1, without imposing higher integrability. -/
theorem IsLeastIntervalSobolevBound.exists_selection_speed_eq {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → Sym E Q} {D : ℝ → ℝ}
    (hD : IsLeastIntervalSobolevBound a b p f D) :
    ∃ (F : ℝ → Sym E Q) (g : ℝ → Fin Q → E), f =ᵐ[volume.restrict (Icc a b)] F ∧
      (∀ t, (List.ofFn (g t) : Multiset E) = (F t).val) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b ∧
        MemLp (fun t => g t i) p (volume.restrict (Icc a b)) ∧
        MemLp (deriv (fun t => g t i)) p (volume.restrict (Icc a b))) ∧
      D =ᵐ[volume.restrict (Icc a b)] (fun x => Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2)) := by
  obtain ⟨F,g,hF,hg,hi,hs⟩ := dls_interval_least_derivative hab hp hD.1
  exact ⟨F,g,hF,hg,hi,hD.ae_eq hs⟩

end BoundaryMinimizers
