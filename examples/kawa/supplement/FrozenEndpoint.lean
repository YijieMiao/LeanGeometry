module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatPotential.PositiveDefinite
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The initial face of the constant-coefficient parabolic solution

Uses the Duhamel potential and quantitative estimates of Qin and contributors,
DifferentialGeometry v1.0.0 (260d78bde1734eea2c25ed8b015c254d680f481f),
module `Analysis.Parabolic.Euclidean.HeatPotential.PositiveDefinite`. No vanishing assumption
on the forcing at the initial time is required.
-/

noncomputable section
namespace KAWA.Frozen
open Matrix MeasureTheory Real Set Filter
open scoped Interval NNReal ENNReal Topology
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "EU" => EuclideanSpace ℝ n

variable {alpha K B : ℝ≥0} {T S : ℝ}
    (a₀ : 0 < alpha) (a₁ : alpha < 1) (hS : 0 < S)
    (A : Matrix n n ℝ) (hA : A.PosDef) (f : ℝ → BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (hb : ∀ r ∈ Icc (0 : ℝ) S, ‖f r‖ ≤ B)
    (hf : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : ℝ) S) univ).domRestrict
        (fun p => f p.time p.space)))

omit [Nonempty n] [CompleteSpace F] in
private theorem zero_data :
    spdHeatDuhamel A hA 0 f = 0 ∧
    spdHeatDuhamelGradient A hA 0 f = 0 ∧
    spdHeatDuhamelHessian A hA 0 f = 0 := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · simp [spdHeatDuhamel, heatDuhamel]
  · simp [spdHeatDuhamelGradient, heatDuhamelGradientMap]
  · simp [spdHeatDuhamelHessian, heatDuhamelHessian]

omit [CompleteSpace F] in
include hS hb in
private theorem solution_limit (x : EU) :
    Tendsto (fun t => spdHeatDuhamel A hA t f x) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) (g := fun t => t * (B : ℝ)) ?_ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hS] with t ht
    unfold spdHeatDuhamel heatDuhamel
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
    calc
      _ ≤ ∫ _s : ℝ in 0..t, (B : ℝ) := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht.1.le _ intervalIntegrable_const
        filter_upwards [hne] with s hst
        intro hs
        refine (heatSup_contract (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) _ _).trans ?_
        rw [spdHeatSource_norm]
        exact hb s ⟨hs.1.le, hs.2.trans ht.2.le⟩
      _ = _ := by simp
  · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.mul (continuous_const (y := (B : ℝ))) |>.tendsto (0 : ℝ)) (s := Ioi 0))

include a₀ a₁ hS hf in
private theorem hessian_limit (x : EU) :
    Tendsto (fun t => spdHeatDuhamelHessian A hA t f x) (𝓝[>] 0) (𝓝 0) := by
  let L := (spdSqrtEquiv A hA).symm
  let k := spdSourceHolderConst A hA alpha K
  let c := (k : ℝ) * heatC2Holder (V := EU) alpha
  have h : Tendsto (fun t => heatDuhamelHessian t (spdHeatSource A hA f) (L x))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun t => c * ((2 / (alpha : ℝ)) * t ^ ((alpha : ℝ) / 2))) ?_ ?_)
    · filter_upwards [Ioo_mem_nhdsGT hS] with t ht
      unfold heatDuhamelHessian
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
      calc
        _ ≤ ∫ s : ℝ in 0..t, heatDuhamelHessianMajor (V := EU) alpha k t s := by
          apply intervalIntegral.norm_integral_le_of_norm_le ht.1.le _
            (heatDuhamelHessianMajor_intble a₀ k)
          filter_upwards [hne] with s hst
          intro hs
          have hu : HolderWith k alpha (spdHeatSource A hA f s) :=
            holderWith_slice_of_parabolicCylinder (f := fun r y => spdHeatSource A hA f r y)
              (spdHeatSource_parabolic_holder A hA f hf)
              (show s ∈ Icc 0 S from ⟨hs.1.le, hs.2.trans ht.2.le⟩)
          unfold heatDuhamelHessianMajor
          rw [mul_right_comm]
          exact heatSupHessian_norm_le_of_holder a₀ a₁.le
            (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) hu _
        _ = _ := by
          unfold heatDuhamelHessianMajor
          rw [intervalIntegral.integral_const_mul, timeHolderHeatScale_int a₀]
    · have ha : 0 < (alpha : ℝ) / 2 := half_pos (by exact_mod_cast a₀)
      have cont : Continuous (fun t : ℝ => c * ((2 / (alpha : ℝ)) * t ^ ((alpha : ℝ) / 2))) :=
        continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const ha.le))
      simpa [Real.zero_rpow ha.ne'] using cont.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  simpa only [map_zero] using! ((pushHess (F := F) L).continuous.tendsto 0).comp h

include a₀ a₁ hS hf in
private theorem rhs_limit (x : EU) :
    Tendsto (fun t => matrixLap A (spdHeatDuhamelHessian A hA t f x) + f t x)
      (𝓝[>] 0) (𝓝 (f 0 x)) := by
  have hm : Continuous (fun H : EU →L[ℝ] EU →L[ℝ] F => matrixLap A H) := by
    unfold matrixLap
    fun_prop
  have htrace : Tendsto (fun t => matrixLap A (spdHeatDuhamelHessian A hA t f x))
      (𝓝[>] 0) (𝓝 (0 : F)) := by
    simpa [matrixLap] using! (hm.tendsto 0).comp (hessian_limit a₀ a₁ hS A hA f hf x)
  have hp : Continuous (fun t => parabolicPoint t x) :=
    Metric.Snowflaking.continuous_toSnowflaking.prodMk continuous_const
  have hf' : ContinuousOn (fun p : ParabolicPoint EU => f p.time p.space)
      (parabolicCylinder (Icc 0 S) univ) :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.continuous a₀)
  have hsrc : Tendsto (fun t => f t x) (𝓝[>] 0) (𝓝 (f 0 x)) := by
    apply (hf' _ (show parabolicPoint 0 x ∈ parabolicCylinder (Icc 0 S) univ from
      ⟨⟨le_rfl, hS.le⟩, mem_univ x⟩)).tendsto.comp (f := fun t => parabolicPoint t x)
    refine tendsto_nhdsWithin_iff.mpr ⟨hp.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hS] with t ht
    exact ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩
  simpa only [zero_add] using! htrace.add hsrc

include a₀ a₁ hS hb hf in
/-- The original (unextended) Duhamel potential has the prescribed initial
right derivative, including when the source does not vanish initially. -/
public theorem spdHeatDuhamel_right_derivative (x : EU) :
    HasDerivWithinAt (fun t => spdHeatDuhamel A hA t f x) (f 0 x) (Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv ?_ ?_ (Ioo_mem_nhdsGT hS) ?_
  · exact fun t ht =>
      (spdHeatDuhamel_pde a₀ a₁ ht A hA f hb hf x).2.2.differentiableAt.differentiableWithinAt
  · unfold ContinuousWithinAt
    simp only [(zero_data A hA f).1, Pi.zero_apply]
    exact (solution_limit hS A hA f hb x).mono_left
      (nhdsWithin_mono _ (Ioo_subset_Ioi_self))
  · refine (rhs_limit a₀ a₁ hS A hA f hf x).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with t ht
    exact (spdHeatDuhamel_pde a₀ a₁ ht A hA f hb hf x).2.2.deriv.symm

/-- Extend in time so that the ambient derivative used by the Schauder
gauge agrees at zero with the right derivative of the original solution.
No spatial differentiability for negative times is claimed. -/
@[expose] public def frozenSolution (t : ℝ) (x : EU) : F :=
  if t < 0 then t • f 0 x else spdHeatDuhamel A hA t f x

omit [Nonempty n] [CompleteSpace F] in
/-- The extension leaves the entire nonnegative-time solution unchanged. -/
public theorem frozenSolution_eq {t : ℝ} (ht : 0 ≤ t) :
    frozenSolution A hA f t = spdHeatDuhamel A hA t f := by
  funext x
  simp [frozenSolution, not_lt_of_ge ht]

include a₀ a₁ hS hb hf in
private theorem extended_derivative_zero (x : EU) :
    HasDerivAt (fun t => frozenSolution A hA f t x) (f 0 x) 0 := by
  have hr : HasDerivWithinAt (fun t => frozenSolution A hA f t x) (f 0 x) (Ici 0) 0 :=
    (spdHeatDuhamel_right_derivative a₀ a₁ hS A hA f hb hf x).congr
      (fun _ ht => congrFun (frozenSolution_eq A hA f ht) x)
      (congrFun (frozenSolution_eq A hA f le_rfl) x)
  have hl : HasDerivWithinAt (fun t => frozenSolution A hA f t x) (f 0 x) (Iic 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • f 0 x) (f 0 x) 0 := by
      simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const (f 0 x)
    have heq : frozenSolution A hA f 0 x = (0 : ℝ) • f 0 x := by
      rw [frozenSolution_eq A hA f le_rfl, (zero_data A hA f).1, zero_smul]
      rfl
    refine hlin.hasDerivWithinAt.congr ?_ heq
    intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [frozenSolution, h]
    · exact heq
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr

include a₀ a₁ hS hb hf in
private theorem closed_pde {t : ℝ} (ht : t ∈ Ico (0 : ℝ) S) (x : EU) :
    HasFDerivAt (frozenSolution A hA f t) (spdHeatDuhamelGradient A hA t f x) x ∧
    HasFDerivAt (spdHeatDuhamelGradient A hA t f) (spdHeatDuhamelHessian A hA t f x) x ∧
    HasDerivAt (fun q => frozenSolution A hA f q x)
      (matrixLap A (spdHeatDuhamelHessian A hA t f x) + f t x) t := by
  rcases ht.1.eq_or_lt with he | h
  · subst t
    obtain ⟨hu, hg, hh⟩ := zero_data A hA f
    rw [frozenSolution_eq A hA f le_rfl, hu, hg, hh]
    refine ⟨hasFDerivAt_const (0 : F) x, hasFDerivAt_const (0 : EU →L[ℝ] F) x, ?_⟩
    simpa [matrixLap] using extended_derivative_zero a₀ a₁ hS A hA f hb hf x
  · obtain ⟨hu, hg, hd⟩ := spdHeatDuhamel_pde a₀ a₁ ⟨h, ht.2⟩ A hA f hb hf x
    rw [frozenSolution_eq A hA f ht.1]
    refine ⟨hu, hg, hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds h] with q hq
    exact congrFun (frozenSolution_eq A hA f hq.le) x

/- Supply any point of the initial face by a one-sided limit from
the positive-time cylinder. This preserves both constants exactly. -/
omit [DecidableEq n] [Nonempty n] in
private theorem closed_trace_bounds {G : Type*} [NormedAddCommGroup G]
    (hT : 0 < T) (g g' : ParabolicPoint EU → G)
    (heq : EqOn g' g (parabolicCylinder (Ioc 0 T) univ))
    (hlim : ∀ x, Tendsto (fun t => g (parabolicPoint t x)) (𝓝[>] 0)
      (𝓝 (g' (parabolicPoint 0 x)))) :
    eSupNormOn (parabolicCylinder (Icc 0 T) univ) g' ≤
      eSupNormOn (parabolicCylinder (Ioc 0 T) univ) g ∧
    eHolderSeminormOn alpha (parabolicCylinder (Icc 0 T) univ) g' ≤
      eHolderSeminormOn alpha (parabolicCylinder (Ioc 0 T) univ) g := by
  let Q := parabolicCylinder (Ioc 0 T) (univ : Set EU)
  let R := parabolicCylinder (Icc 0 T) (univ : Set EU)
  have approx : ∀ p ∈ R, ∃ z : ℝ → ParabolicPoint EU, (∀ᶠ s in 𝓝[>] (0 : ℝ), z s ∈ Q) ∧
      Tendsto z (𝓝[>] 0) (𝓝 p) ∧ Tendsto (g ∘ z) (𝓝[>] 0) (𝓝 (g' p)) := by
    intro p hp
    rcases hp.1.1.eq_or_lt with he | h
    · have hp0 : parabolicPoint 0 p.space = p := by rw [he, parabolicPoint_time_space]
      refine ⟨fun t => parabolicPoint t p.space, ?_, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        exact ⟨⟨ht.1, ht.2.le⟩, mem_univ _⟩
      · have hp' : Continuous (fun t => parabolicPoint t p.space) :=
          Metric.Snowflaking.continuous_toSnowflaking.prodMk continuous_const
        simpa only [hp0] using hp'.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
      · simpa only [hp0] using! hlim p.space
    · have hp' : p ∈ Q := ⟨⟨h, hp.1.2⟩, hp.2⟩
      refine ⟨fun _ => p, Eventually.of_forall fun _ => hp', tendsto_const_nhds, ?_⟩
      rw [heq hp']
      exact tendsto_const_nhds
  constructor
  · rw [eSupNormOn_le]
    intro p hp
    obtain ⟨z, hz, _, hg⟩ := approx p hp
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hg.norm) ?_
    filter_upwards [hz] with t ht
    exact norm_le_eSupNormOn Q g (z t) ht
  · unfold eHolderSeminormOn eHolderNorm
    apply le_iInf₂
    intro C hC
    apply HolderWith.eHolderNorm_le (C := C)
    intro p q
    obtain ⟨z, hz, hp, hg⟩ := approx p p.2
    obtain ⟨w, hw, hq, hh⟩ := approx q q.2
    refine le_of_tendsto_of_tendsto (hg.edist hh)
      (((ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := C))).tendsto _).comp
        ((hp.edist hq).ennrpow_const (alpha : ℝ))) ?_
    filter_upwards [hz, hw] with t ht hu
    exact hC ⟨z t, ht⟩ ⟨w t, hu⟩

include a₀ a₁ hb hf in
/-- The full parabolic gauge on the closed cylinder has the very same bound
as Qin's positive-time estimate. This includes the Hölder seminorms across
the initial face for both the second spatial jet and the time derivative. -/
public theorem frozenSolution_schauder (hT : 0 < T) (hTS : T < S) :
    eParabolicC2HolderGaugeOn alpha (parabolicCylinder (Icc 0 T) univ)
      (frozenSolution A hA f) ≤ spdHeatPotentialSchauderConst A hA alpha K B T := by
  have hS' := hT.trans hTS
  let Q := parabolicCylinder (Ioc 0 T) (univ : Set EU)
  let R := parabolicCylinder (Icc 0 T) (univ : Set EU)
  let u := fun t => spdHeatDuhamel A hA t f
  let v := frozenSolution A hA f
  have hjet : ∀ j, EqOn (parabolicSpatialJet j v) (parabolicSpatialJet j u) Q := by
    intro j p hp
    unfold parabolicSpatialJet v u
    rw [frozenSolution_eq A hA f hp.1.1.le]
  have htime : EqOn (parabolicTimeDerivative v) (parabolicTimeDerivative u) Q := by
    intro p hp
    have ht : p.time ∈ Ioo (0 : ℝ) S := ⟨hp.1.1, hp.1.2.trans_lt hTS⟩
    exact (closed_pde a₀ a₁ hS' A hA f hb hf ⟨ht.1.le, ht.2⟩ p.space).2.2.deriv.trans
      (spdHeatDuhamel_pde a₀ a₁ ht A hA f hb hf p.space).2.2.deriv.symm
  have hv0 : v 0 = 0 := (frozenSolution_eq A hA f le_rfl).trans (zero_data A hA f).1
  have hj : ∀ j, eSupNormOn R (parabolicSpatialJet j v) ≤
      eSupNormOn Q (parabolicSpatialJet j u) := by
    intro j
    rw [eSupNormOn_le]
    intro p hp
    rcases hp.1.1.eq_or_lt with h | h
    · unfold parabolicSpatialJet
      rw [← h, hv0]
      cases j with
      | zero => simp
      | succ j =>
        change ENNReal.ofReal ‖iteratedFDeriv ℝ (j + 1) (fun _ : EU => (0 : F)) p.space‖ ≤ _
        simp
    · have hp' : p ∈ Q := ⟨⟨h, hp.1.2⟩, hp.2⟩
      rw [hjet j hp']
      exact norm_le_eSupNormOn Q _ _ hp'
  have hd := closed_trace_bounds (alpha := alpha) hT _ _ htime (by
    intro x
    have hzero : parabolicTimeDerivative v (parabolicPoint 0 x) = f 0 x :=
      (extended_derivative_zero a₀ a₁ hS' A hA f hb hf x).deriv
    rw [hzero]
    refine (rhs_limit a₀ a₁ hS' A hA f hf x).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS'] with t ht
    exact (spdHeatDuhamel_pde a₀ a₁ ht A hA f hb hf x).2.2.deriv.symm)
  have hh := closed_trace_bounds (alpha := alpha) hT _ _ (hjet 2) (by
    intro x
    simp only [parabolicSpatialJet, parabolicPoint_time, parabolicPoint_space, hv0]
    have hh0 : iteratedFDeriv ℝ 2 (0 : EU → F) x = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0) (0 : F)) x
    rw [hh0]
    let L := hessianCurryEquiv EU F
    have hl := (L.symm.continuous.tendsto 0).comp (hessian_limit a₀ a₁ hS' A hA f hf x)
    rw [map_zero] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS'] with t ht
    have h := spdHeatDuhamel_pde a₀ a₁ ht A hA f hb hf
    exact L.symm_apply_eq.mpr
      (hessianCurryEquiv_iteratedFDeriv_two _ _ _ (fun y => (h y).1)
        (fun y => (h y).2.1) x).symm)
  apply le_trans _ (spdHeatDuhamel_schauder_estimate_euclidean a₀ a₁ hT.le hTS A hA f hb hf)
  exact add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum fun j _ => hj j) hd.1) hh.2) hd.2

include a₀ a₁ hb hf in
/-- The zero-initial heat equation with a fixed positive definite coefficient
matrix, on the full closed time slab. The forcing may have nonzero initial
trace. The returned time derivative for the original Duhamel potential is
taken within the slab. For the extended function it is an ambient derivative. -/
public theorem frozenSolution_closed (hT : 0 < T) (hTS : T < S) :
    frozenSolution A hA f 0 = 0 ∧
    spdHeatDuhamelGradient A hA 0 f = 0 ∧ spdHeatDuhamelHessian A hA 0 f = 0 ∧
    (∀ t ∈ Icc 0 T, ∀ x,
      HasFDerivAt (frozenSolution A hA f t) (spdHeatDuhamelGradient A hA t f x) x ∧
      HasFDerivAt (spdHeatDuhamelGradient A hA t f) (spdHeatDuhamelHessian A hA t f x) x ∧
      HasDerivAt (fun q => frozenSolution A hA f q x)
        (matrixLap A (spdHeatDuhamelHessian A hA t f x) + f t x) t ∧
      HasDerivWithinAt (fun q => spdHeatDuhamel A hA q f x)
        (matrixLap A (spdHeatDuhamelHessian A hA t f x) + f t x) (Icc 0 T) t) ∧
    IsParabolicC2On (parabolicCylinder (Icc 0 T) univ) (frozenSolution A hA f) ∧
    eParabolicC2HolderGaugeOn alpha (parabolicCylinder (Icc 0 T) univ)
      (frozenSolution A hA f) ≤ spdHeatPotentialSchauderConst A hA alpha K B T := by
  let u := frozenSolution A hA f
  have h := fun t (ht : t ∈ Icc 0 T) =>
    closed_pde a₀ a₁ (hT.trans hTS) A hA f hb hf ⟨ht.1, ht.2.trans_lt hTS⟩
  have hest := frozenSolution_schauder a₀ a₁ A hA f hb hf hT hTS
  obtain ⟨hu, hg, hh⟩ := zero_data A hA f
  refine ⟨(frozenSolution_eq A hA f le_rfl).trans hu, hg, hh, ?_, ⟨?_, ?_⟩, hest⟩
  · intro t ht x
    obtain ⟨h₁, h₂, h₃⟩ := h t ht x
    exact ⟨h₁, h₂, h₃, h₃.hasDerivWithinAt.congr
      (fun q hq => congrFun (frozenSolution_eq A hA f hq.1).symm x)
      (congrFun (frozenSolution_eq A hA f ht.1).symm x)⟩
  · intro p hp
    apply ContDiff.contDiffAt
    have ht := h p.time hp.1
    apply (contDiff_succ_iff_fderiv (n := 1)).mpr
    refine ⟨fun x => (ht x).1.differentiableAt, by simp, ?_⟩
    have hd : fderiv ℝ (u p.time) = spdHeatDuhamelGradient A hA p.time f :=
      funext fun y => (ht y).1.fderiv
    change ContDiff ℝ 1 (fderiv ℝ (u p.time))
    rw [hd, contDiff_one_iff_fderiv]
    refine ⟨fun x => (ht x).2.1.differentiableAt, ?_⟩
    have hd₂ : fderiv ℝ (spdHeatDuhamelGradient A hA p.time f) =
        (hessianCurryEquiv EU F) ∘ (iteratedFDeriv ℝ 2 (u p.time)) := by
      funext x
      rw [(ht x).2.1.fderiv]
      exact (hessianCurryEquiv_iteratedFDeriv_two _ _ _
        (fun y => (ht y).1) (fun y => (ht y).2.1) x).symm
    rw [hd₂]
    apply (hessianCurryEquiv EU F).continuous.comp
    exact (holderWith_slice_of_parabolicCylinder
      (f := fun t => iteratedFDeriv ℝ 2 (u t))
      (parabolicSpatialJet_holderWith_restrict hest) hp.1).continuous a₀
  · exact fun p hp => (h p.time hp.1 p.space).2.2.differentiableAt

include a₀ a₁ hS hb hf in
/-- Existence and Schauder estimate on a single closed slab, with no
condition on the forcing beyond that slab. All derivatives in the
conclusion are intrinsic to the output function. The Hessian is curried
using the Fréchet derivative of its first derivative. -/
public theorem exists_spdHeat_closed :
    ∃ u : ℝ → EU → F,
      u 0 = 0 ∧
      (∀ x, fderiv ℝ (fderiv ℝ (u 0)) x = 0 ∧
        HasDerivWithinAt (fun t => u t x) (f 0 x) (Icc 0 S) 0) ∧
      IsParabolicC2On (parabolicCylinder (Icc 0 S) univ) u ∧
      (∀ t ∈ Icc 0 S, ∀ x, HasDerivAt (fun r => u r x)
        (matrixLap A (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) t) ∧
      eParabolicC2HolderGaugeOn alpha (parabolicCylinder (Icc 0 S) univ) u ≤
        spdHeatPotentialSchauderConst A hA alpha K B S := by
  let g := fun t => f (min t S)
  have hg : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : ℝ) (S + 1)) univ).domRestrict
        (fun p => g p.time p.space)) := by
    let Q := parabolicCylinder (Icc 0 S) (univ : Set EU)
    let R := parabolicCylinder (Icc 0 (S + 1)) (univ : Set EU)
    let c : R → Q := fun p =>
      ⟨parabolicPoint (min p.val.time S) p.val.space,
        ⟨le_min p.property.1.1 hS.le, min_le_right _ _⟩, mem_univ _⟩
    intro p q
    refine hf.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint (min p.val.time S) p.val.space)
      (parabolicPoint (min q.val.time S) q.val.space) ≤ edist p.val q.val
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    rw [dist_parabolicPoint, hpq]
    refine max_le_max (Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)) le_rfl
    simpa using abs_min_sub_min_le_max p.val.time S q.val.time S
  have hb' : ∀ t ∈ Icc (0 : ℝ) (S + 1), ‖g t‖ ≤ B :=
    fun t ht => hb _ ⟨le_min ht.1 hS.le, min_le_right _ _⟩
  obtain ⟨hu, _, _, hpde, hreg, hest⟩ :=
    frozenSolution_closed a₀ a₁ A hA g hb' hg hS (lt_add_one S)
  let u := frozenSolution A hA g
  have hsol : ∀ t ∈ Icc 0 S, ∀ x, HasDerivAt (fun r => u r x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) t := by
    intro t ht x
    have hd : fderiv ℝ (u t) = spdHeatDuhamelGradient A hA t g :=
      funext fun y => (hpde t ht y).1.fderiv
    rw [hd, (hpde t ht x).2.1.fderiv]
    have hgt : g t = f t := congrArg f (min_eq_left ht.2)
    rw [← hgt]
    exact (hpde t ht x).2.2.1
  refine ⟨u, hu, ?_, hreg, hsol, hest⟩
  intro x
  have hh : fderiv ℝ (fderiv ℝ (u 0)) x = 0 := by
    change fderiv ℝ (fderiv ℝ (frozenSolution A hA g 0)) x = 0
    rw [hu]
    simp
  refine ⟨hh, ?_⟩
  have h := hsol 0 ⟨le_rfl, hS.le⟩ x
  rw [hh] at h
  simpa [matrixLap] using h.hasDerivWithinAt (s := Icc (0 : ℝ) S)

end KAWA.Frozen
