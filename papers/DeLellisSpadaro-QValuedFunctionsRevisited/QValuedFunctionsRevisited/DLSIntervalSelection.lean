module

public import QValuedFunctionsRevisited.PathSelection
public import QValuedFunctionsRevisited.MatchingTopology
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Sobolev interval selections and exact speed of the unordered path

A continuous labeling preserves the distance from each base point on a small
neighborhood, even when sheets agree at that point. Hence at any time where
the labels have derivatives the metric speed equals their Hilbert product norm.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
attribute [local instance] matchingMetric
variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ}

private theorem exists_pairing_cost {s t : Sym E Q} {a b : Fin Q → E}
    (ha : (List.ofFn a : Multiset E) = s.val) (hb : (List.ofFn b : Multiset E) = t.val) :
    ∃ p : Equiv.Perm (Fin Q), pairingCost a (b ∘ p) = matchingDist s t := by
  obtain ⟨r,hr⟩ := enumeration_perm (ha.trans (ofFn_sheets _).symm)
  obtain ⟨u,hu⟩ := enumeration_perm (hb.trans (ofFn_sheets _).symm)
  obtain ⟨p,hp⟩ := matchingDist_attained s t
  refine ⟨r.trans (p.trans u.symm),?_⟩
  rw [←hr,←hu]
  have eq : (sheets t ∘ u) ∘ (r.trans (p.trans u.symm)) = (sheets t ∘ p) ∘ r := by
    funext i
    simp
  rw [eq,pairingCost_relabel,pairingCost_eq]
  exact hp.symm

/-- Every continuous labeling realizes the matching distance to its value
at the base point throughout some neighborhood, including at collisions. -/
theorem eventually_matchingDist_eq_pairingCost {X : Type*} [TopologicalSpace X]
    {f : X → Sym E Q} {g : X → Fin Q → E} {x : X}
    (hg : ∀ y, (List.ofFn (g y) : Multiset E) = (f y).val) (hc : ContinuousAt g x) :
    ∀ᶠ y in 𝓝 x, matchingDist (f y) (f x) = pairingCost (g y) (g x) := by
  classical
  have hh (p : Equiv.Perm (Fin Q)) :
      ∀ᶠ y in 𝓝 x, pairingCost (g y) (g x) ≤ pairingCost (g y) (g x ∘ p) := by
    by_cases heq : g x ∘ p = g x
    · exact .of_forall fun _ => by rw [heq]
    · have hc' := ((PiLp.continuous_toLp 2 _).continuousAt.comp hc)
      have hpos : 0 < pairingCost (g x) (g x ∘ p) :=
        dist_pos.mpr (fun h => heq (congrArg WithLp.ofLp h).symm)
      have h₀ : pairingCost (g x) (g x) = 0 := dist_self _
      have hlt : ∀ᶠ y in 𝓝 x, pairingCost (g y) (g x) < pairingCost (g y) (g x ∘ p) :=
        (hc'.dist continuousAt_const).eventually_lt (hc'.dist continuousAt_const) (h₀.trans_lt hpos)
      exact hlt.mono fun _ h => h.le
  filter_upwards [Filter.eventually_all.mpr hh] with y hy
  obtain ⟨p,hp⟩ := exists_pairing_cost (hg y) (hg x)
  exact le_antisymm (matchingDist_le_pairingCost _ _ (hg y) (hg x)) ((hy p).trans_eq hp)

variable [NormedSpace ℝ E]

/-- If the selection has ordinary velocities vᵢ at x, the metric speed of
the Q-valued path exists there and is the Euclidean product of the velocities. -/
theorem metric_speed_of_selection {f : ℝ → Sym E Q} {g : ℝ → Fin Q → E}
    {v : Fin Q → E} {x : ℝ} (hg : ∀ y, (List.ofFn (g y) : Multiset E) = (f y).val)
    (hd : ∀ i, HasDerivAt (fun t => g t i) (v i) x) :
    Tendsto (fun y => matchingDist (f y) (f x) / |y-x|) (𝓝[≠] x)
      (𝓝 (Real.sqrt (∑ i, ‖v i‖^2))) := by
  have h := hasDerivAt_pi.mpr hd
  have hp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Q => E)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hp).norm
  have hnear := (eventually_matchingDist_eq_pairingCost hg h.continuousAt).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x)
  rw [← PiLp.norm_eq_of_L2 (WithLp.toLp 2 v)]
  apply hlim.congr'
  filter_upwards [hnear] with y hy
  rw [hy,pairingCost,dist_eq_norm,slope_def_module,norm_smul]
  simp [div_eq_inv_mul,Real.norm_eq_abs]

variable [FiniteDimensional ℝ E]

/-- From the integral estimate (1.2) obtain Sobolev sheets on the *closed*
interval, a simultaneous endpoint labeling, and the exact metric speed almost
everywhere, bounded by the chosen upper gradient. -/
theorem sobolev_selection_of_integral_bound {a b : ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → Sym E Q} {B : ℝ → ℝ}
    (hB : MemLp B p (volume.restrict (Icc a b)))
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      matchingDist (f x) (f y) ≤ ∫ t in x..y, B t) :
    ∃ g : ℝ → Fin Q → E, (∀ t, (List.ofFn (g t) : Multiset E) = (f t).val) ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b) ∧
      (∀ i, MemLp (deriv (fun t => g t i)) p (volume.restrict (Icc a b))) ∧
      ∀ᵐ x ∂volume.restrict (Icc a b),
        (∀ i, DifferentiableAt ℝ (fun t => g t i) x) ∧
        (∀ i, ‖deriv (fun t => g t i) x‖ ≤ B x) ∧
        Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2) ≤ B x ∧
        Tendsto (fun y => matchingDist (f y) (f x) / |y-x|) (𝓝[≠] x)
          (𝓝 (Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2))) := by
  let V (x : ℝ) := ∫ t in a..x, B t
  have hInt := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hB.integrable hp)
  have hV := hInt.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hadd {x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      V y - V x = ∫ t in x..y, B t := intervalIntegral.integral_interval_sub_left
    (hInt.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)) (hInt.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
  obtain ⟨g,hg,hac,hcost⟩ := exists_ac_path_selection f V hV (fun x hx y hy hxy => by
    rw [hadd hx hy]
    exact hf _ (uIcc_of_le hab ▸ hx) _ (uIcc_of_le hab ▸ hy) hxy)
  have hd (i) := (hac i).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hae : ∀ᵐ x ∂volume.restrict (Icc a b),
      (∀ i, DifferentiableAt ℝ (fun t => g t i) x) ∧
      (∀ i, ‖deriv (fun t => g t i) x‖ ≤ B x) ∧
      Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2) ≤ B x ∧
      Tendsto (fun y => matchingDist (f y) (f x) / |y-x|) (𝓝[≠] x)
        (𝓝 (Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2))) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    have hbd : ∀ᵐ x : ℝ, x ≠ a ∧ x ≠ b := (by simp [ae_iff] : ∀ᵐ x : ℝ, x ≠ a).and
      (by simp [ae_iff] : ∀ᵐ x : ℝ, x ≠ b)
    filter_upwards [ae_all_iff.mpr hd,hInt.ae_hasDerivAt_integral,hbd] with x hg' hV' hn hx
    have hxi : x ∈ uIcc a b := uIcc_of_le hab ▸ hx
    have hs (i) := hg' i hxi
    have hspeed := metric_speed_of_selection hg (fun i => (hs i).hasDerivAt)
    have hcmp := (hV' hxi a left_mem_uIcc).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
    rw [slope_fun_def_field] at hcmp
    have bound : Real.sqrt (∑ i, ‖deriv (fun t => g t i) x‖^2) ≤ B x := by
      apply le_of_tendsto_of_tendsto (hspeed.mono_left (nhdsGT_le_nhdsNE x)) hcmp
      have hmem : Icc a b ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (lt_of_le_of_ne hx.1 hn.1.symm) (lt_of_le_of_ne hx.2 hn.2))
      filter_upwards [hmem,self_mem_nhdsWithin] with y hy hxy
      change x < y at hxy
      rw [abs_of_pos (sub_pos.mpr hxy)]
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hxy.le)
      change matchingDist (f y) (f x) ≤ V y - V x
      rw [matchingDist_comm,hadd hxi (uIcc_of_le hab ▸ hy)]
      exact hf x hx y hy hxy.le
    refine ⟨hs,fun i => ?_,bound,hspeed⟩
    refine (PiLp.norm_apply_le (WithLp.toLp 2 (fun i => deriv (fun t => g t i) x)) i).trans ?_
    simpa only [PiLp.norm_eq_of_L2] using bound
  refine ⟨g,hg,hac,fun i => hB.mono (aestronglyMeasurable_deriv _ _) ?_,hae⟩
  filter_upwards [hae] with x hx using (hx.2.1 i).trans (le_abs_self _)

end BoundaryMinimizers
