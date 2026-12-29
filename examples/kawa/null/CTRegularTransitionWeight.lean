module

public import CTRegularTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of the effective coefficient along a component

Collins–Tosatti, arXiv:1304.5216v5, p. 15, following (3.3). A transverse
point on the component and agreement on a frequently finite restriction
determine the product of the logarithmic constant and exponent. No separate
normalization of those two factors is needed.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace KAWA.CT

variable {X ι : Type*} [TopologicalSpace X] {s : Finset ι} {i : ι}
  {α β : ι → ℝ} {z z' u : ι → X → ℂ} {g k : X → ℝ} {x : X}

private theorem normalCrossing_weight_le (hi : i ∈ s) (hx : z i x = 0)
    (ho : ∀ j ∈ s, j ≠ i → z j x ≠ 0) (hz : ∀ j ∈ s, ContinuousAt (z j) x)
    (hg : ContinuousAt g x) (hk : ContinuousAt k x)
    (he : ∃ᶠ y in 𝓝 x, normalCrossing s α z g y = normalCrossing s β z k y ∧
      normalCrossing s β z k y ≠ ⊥) : α i ≤ β i := by
  by_contra! hlt
  let P (y : X) := ∏ j ∈ s, (‖z j y‖ ^ 2) ^ (α j - β j)
  have hp : ContinuousAt P x := by
    apply tendsto_finsetProd
    intro j hj
    apply ((hz j hj).norm.pow 2).rpow_const
    by_cases hj' : j = i
    · exact Or.inr (hj' ▸ (sub_nonneg.mpr hlt.le))
    exact Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ho j hj hj')))
  have h0 : P x = 0 := by
    apply Finset.prod_eq_zero hi
    rw [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.zero_rpow (sub_pos.mpr hlt).ne']
  have hsep := hp.eventually_lt (Real.continuous_exp.continuousAt.comp (hk.sub hg)) (by rw [h0]; exact Real.exp_pos _)
  obtain ⟨y, ⟨hyk, hyn⟩, hpy⟩ := (he.and_eventually hsep).exists
  have hy : ∀ j ∈ s, z j y ≠ 0 := by
    intro j hj h
    exact hyn (normalCrossing_bot.mpr ⟨j, hj, h⟩)
  rw [normalCrossing_finite hy, normalCrossing_finite hy, WithBot.coe_eq_coe] at hyk
  have hprod (j : ι) (hj : j ∈ s) : 0 < (‖z j y‖ ^ 2) ^ (α j - β j) :=
    Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hy j hj))) _
  have hlog := (Real.log_lt_iff_lt_exp (Finset.prod_pos hprod)).mpr hpy
  rw [Real.log_prod (fun j hj ↦ (hprod j hj).ne')] at hlog
  have hsum : (∑ j ∈ s, Real.log ((‖z j y‖ ^ 2) ^ (α j - β j))) =
      (∑ j ∈ s, α j * Real.log (‖z j y‖ ^ 2)) -
      (∑ j ∈ s, β j * Real.log (‖z j y‖ ^ 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Real.log_rpow (sq_pos_of_pos (norm_pos_iff.mpr (hy j hj))), sub_mul]
  rw [hsum, Pi.sub_apply] at hlog
  linarith only [hyk, hlog]

/-- Agreement along a restriction determines the effective coefficient of a
component at a point away from the other components, even with unit transitions. -/
theorem normalCrossing_weight_eq (hi : i ∈ s) (hx : z i x = 0)
    (ho : ∀ j ∈ s, j ≠ i → z j x ≠ 0) (hz : ∀ j ∈ s, ContinuousAt (z j) x)
    (hu : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, ContinuousAt (u j) y ∧
      u j y ≠ 0 ∧ z' j y = u j y * z j y)
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hk : ∀ᶠ y in 𝓝 x, ContinuousAt k y)
    (he : ∃ᶠ y in 𝓝 x, normalCrossing s α z g y = normalCrossing s β z' k y ∧
      normalCrossing s β z' k y ≠ ⊥) : α i = β i := by
  obtain ⟨d, hd, h⟩ := normalCrossing_diffAt β hu hg hk
  have hh : ∃ᶠ y in 𝓝 x, normalCrossing s α z g y = normalCrossing s β z (g + d) y ∧
      normalCrossing s β z (g + d) y ≠ ⊥ := by
    refine (he.and_eventually h).mono fun y hy ↦ ?_
    have h' : normalCrossing s β z' k y = normalCrossing s β z (g + d) y := by
      rw [hy.2, normalCrossing, normalCrossing, Pi.add_apply, WithBot.coe_add, add_assoc]
    rw [← h']
    exact hy.1
  have hc := hg.self_of_nhds
  have hc' := hc.add hd.self_of_nhds
  exact le_antisymm (normalCrossing_weight_le hi hx ho hz hc hc' hh)
    (normalCrossing_weight_le hi hx ho hz hc' hc
      (hh.mono fun _ h' ↦ ⟨h'.1.symm, h'.1 ▸ h'.2⟩))

/-- Infer the effective coefficients from transverse agreement, then transport
the continuous difference to any point of the overlap, including intersections. -/
theorem normalCrossing_diffAt_of_restriction
    (hu : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, ContinuousAt (u j) y ∧
      u j y ≠ 0 ∧ z' j y = u j y * z j y)
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hk : ∀ᶠ y in 𝓝 x, ContinuousAt k y)
    (htrans : ∀ i ∈ s, ∃ p : X, z i p = 0 ∧ (∀ j ∈ s, j ≠ i → z j p ≠ 0) ∧
      (∀ j ∈ s, ContinuousAt (z j) p) ∧
      (∀ᶠ y in 𝓝 p, ∀ j ∈ s, ContinuousAt (u j) y ∧
        u j y ≠ 0 ∧ z' j y = u j y * z j y) ∧
      (∀ᶠ y in 𝓝 p, ContinuousAt g y) ∧ (∀ᶠ y in 𝓝 p, ContinuousAt k y) ∧
      ∃ᶠ y in 𝓝 p, normalCrossing s α z g y = normalCrossing s β z' k y ∧
        normalCrossing s β z' k y ≠ ⊥) :
    DiffAt (normalCrossing s β z' k) (normalCrossing s α z g) x := by
  have heq (i : ι) (hi : i ∈ s) : α i = β i := by
    obtain ⟨p, hp, ho, hz, hu', hg', hk', he⟩ := htrans i hi
    exact normalCrossing_weight_eq hi hp ho hz hu' hg' hk' he
  have hb : normalCrossing s β z' k = normalCrossing s α z' k := by
    funext y
    unfold normalCrossing
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [heq i hi]
  rw [hb]
  exact normalCrossing_diffAt α hu hg hk

end KAWA.CT
