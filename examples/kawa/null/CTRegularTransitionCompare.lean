module

public import CTRegularTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of unequal normal-crossing coefficients

Collins–Tosatti, arXiv:1304.5216v5, p. 17, on a chart after simultaneous
principalization. The effective coefficients are indexed by the same active
components. At common poles the comparison is equality, which still suffices
for the maximum to choose the second branch. Off the poles it is strict.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace KAWA.CT

variable {X ι : Type*} {s : Finset ι} {α β : ι → ℝ} {z : ι → X → ℂ}
  {g k : X → ℝ} {x : X}

/-- The second branch in the maximum on p. 17 for positive ν.
Mapping the real multiple preserves the value at a pole. -/
def scaledBranch (ν ρ : ℝ) (b : WithBot ℝ) : WithBot ℝ :=
  WithBot.map (ν * ·) b + ↑((1 - ν) * ρ)

private theorem compare_of_product_lt {ν : ℝ} (hν : ν < 1) {y : X}
    (h : poleLog 1 (∏ i ∈ s, (‖z i y‖ ^ 2) ^ (α i - ν * β i)) <
      ↑(ν * k y - g y)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    normalCrossing s α z g y ≤ scaledBranch ν ρ (normalCrossing s β z k y) ∧
      (normalCrossing s α z g y < scaledBranch ν ρ (normalCrossing s β z k y) ↔
        normalCrossing s α z g y ≠ ⊥) := by
  by_cases hz : ∃ i ∈ s, z i y = 0
  · rw [normalCrossing_bot.mpr hz, normalCrossing_bot.mpr hz, scaledBranch,
      WithBot.map_bot, WithBot.bot_add]
    exact ⟨le_rfl, iff_of_false (lt_irrefl _) (not_not.mpr rfl)⟩
  push Not at hz
  have hp (i : ι) (hi : i ∈ s) :
      0 < (‖z i y‖ ^ 2) ^ (α i - ν * β i) :=
    Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i hi))) _
  rw [poleLog, ite_eq_right (Finset.prod_pos hp).ne', WithBot.coe_lt_coe, one_mul,
    Real.log_prod (fun i hi ↦ (hp i hi).ne')] at h
  have he : (∑ i ∈ s, Real.log ((‖z i y‖ ^ 2) ^ (α i - ν * β i))) =
      (∑ i ∈ s, α i * Real.log (‖z i y‖ ^ 2)) -
        ν * ∑ i ∈ s, β i * Real.log (‖z i y‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_rpow (sq_pos_of_pos (norm_pos_iff.mpr (hz i hi))), sub_mul, mul_assoc]
  rw [he] at h
  rw [normalCrossing_finite hz, normalCrossing_finite hz, scaledBranch,
    WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_lt_coe]
  have hlt : (∑ i ∈ s, α i * Real.log (‖z i y‖ ^ 2)) + g y <
      ν * ((∑ i ∈ s, β i * Real.log (‖z i y‖ ^ 2)) + k y) + (1 - ν) * ρ := by
    linarith only [h, mul_nonneg (sub_nonneg.mpr hν.le) hρ]
  exact ⟨hlt.le, iff_of_true hlt WithBot.coe_ne_bot⟩

variable [TopologicalSpace X]

set_option maxHeartbeats 700000 in

/-- A single neighborhood works for all sufficiently small positive scales and all
nonnegative values of the varying smooth correction. The second effective weights
may be arbitrary because only the positive first weights matter at scale zero. -/
theorem normalCrossing_compare (β : ι → ℝ) (hα : ∀ i ∈ s, 0 < α i)
    (hz : ∀ i ∈ s, ContinuousAt (z i) x) (hx : ∃ i ∈ s, z i x = 0)
    (hg : ContinuousAt g x) (hk : ContinuousAt k x) :
    ∃ U ∈ 𝓝 x, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ y ∈ U, ∀ ρ : ℝ, 0 ≤ ρ →
      normalCrossing s α z g y ≤ scaledBranch ν ρ (normalCrossing s β z k y) ∧
        (normalCrossing s α z g y < scaledBranch ν ρ (normalCrossing s β z k y) ↔
          normalCrossing s α z g y ≠ ⊥) := by
  let p : ℝ × X → ℝ := fun t ↦ ∏ i ∈ s, (‖z i t.2‖ ^ 2) ^ (α i - t.1 * β i)
  have hp : ContinuousAt p (0, x) := by
    apply tendsto_finsetProd
    intro i hi
    exact ((((hz i hi).comp continuousAt_snd).norm.pow 2).rpow
      (continuousAt_const.sub (continuousAt_fst.mul continuousAt_const))
      (Or.inr (by
        change 0 < α i - 0 * β i
        simpa only [zero_mul, sub_zero] using hα i hi))).tendsto
  have hp0 : p (0, x) = 0 := by
    obtain ⟨i, hi, hxi⟩ := hx
    apply Finset.prod_eq_zero hi
    simp only [hxi, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sub_zero, Real.zero_rpow (hα i hi).ne']
  have hL := poleLog_continuousAt zero_lt_one hp
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
  have hR : ContinuousAt (fun t : ℝ × X ↦ (↑(t.1 * k t.2 - g t.2) : WithBot ℝ)) (0, x) :=
    WithBot.continuous_coe.continuousAt.comp
      ((continuousAt_fst.mul (hk.comp continuousAt_snd)).sub (hg.comp continuousAt_snd))
  have hne := hL.eventually_lt hR (by rw [poleLog_bot.mpr hp0]; exact WithBot.bot_lt_coe _)
  rw [nhds_prod_eq] at hne
  obtain ⟨V, hV, U, hU, hsep⟩ := Filter.mem_prod_iff.mp hne
  refine ⟨U, hU, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hV,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ν hν hν₁
  intro y hy
  exact compare_of_product_lt hν₁ (hsep (show (ν, y) ∈ V ×ˢ U from ⟨hν, hy⟩))

end KAWA.CT
