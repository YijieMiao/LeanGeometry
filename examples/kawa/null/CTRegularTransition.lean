module

public import CTLogModel
public import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Normal-crossing coordinates and continuous differences

Collins–Tosatti, arXiv:1304.5216v5, p. 15, (3.3). The finite set indexes
the active divisors, after matching the two charts by their components.
The effective coefficient is the product of the overall logarithmic constant
and the individual exponent. Equality of these products suffices.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace KAWA.CT

variable {X ι : Type*} {s : Finset ι}
  {α β : ι → ℝ} {z z' u : ι → X → ℂ} {g g' : X → ℝ} {x : X}

/-- A weighted logarithm of a normal-crossing divisor, with finite remainder.
The index set lists only active components, so zero weights are omitted. -/
def normalCrossing (s : Finset ι) (α : ι → ℝ) (z : ι → X → ℂ) (g : X → ℝ)
    (x : X) : WithBot ℝ :=
  (∑ i ∈ s, poleLog (α i) (‖z i x‖ ^ 2)) + ↑(g x)

theorem normalCrossing_bot :
    normalCrossing s α z g x = ⊥ ↔ ∃ i ∈ s, z i x = 0 := by
  simp only [normalCrossing, WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot,
    WithBot.sum_eq_bot_iff, poleLog_bot, sq_eq_zero_iff, norm_eq_zero]

theorem normalCrossing_finite (h : ∀ i ∈ s, z i x ≠ 0) :
    normalCrossing s α z g x =
      ↑((∑ i ∈ s, α i * Real.log (‖z i x‖ ^ 2)) + g x) := by
  rw [normalCrossing, WithBot.coe_add, WithBot.coe_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [poleLog, ite_eq_right (pow_ne_zero _ (norm_ne_zero_iff.mpr (h i hi)))]

/-- Exact relation with the single product inside the logarithm in (3.3).
The equality also covers a zero product and an empty family of divisors. -/
theorem normalCrossing_eq_log_product (c : ℝ) (hα : ∀ i ∈ s, 0 < α i) :
    normalCrossing s (fun i ↦ c * α i) z g x =
      poleLog c (∏ i ∈ s, (‖z i x‖ ^ 2) ^ (α i)) + ↑(g x) := by
  by_cases hz : ∃ i ∈ s, z i x = 0
  · rw [normalCrossing_bot.mpr hz]
    obtain ⟨i, hi, hzi⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [hzi, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Real.zero_rpow (hα i hi).ne']), poleLog_bot.mpr rfl, WithBot.bot_add]
  push Not at hz
  have hprod (i : ι) (hi : i ∈ s) : 0 < (‖z i x‖ ^ 2) ^ (α i) :=
    Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i hi))) _
  rw [normalCrossing_finite hz, poleLog, ite_eq_right (Finset.prod_pos hprod).ne',
    Real.log_prod (fun i hi ↦ (hprod i hi).ne'), Finset.mul_sum, WithBot.coe_add]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Real.log_rpow (sq_pos_of_pos (norm_pos_iff.mpr (hz i hi))), mul_assoc]

theorem poleLog_unit (a : ℝ) (b w : ℂ) (hb : b ≠ 0) :
    poleLog a (‖b * w‖ ^ 2) = poleLog a (‖w‖ ^ 2) + ↑(a * Real.log (‖b‖ ^ 2)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      poleLog_bot.mpr rfl, WithBot.bot_add]
  have h₁ := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h₂ := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [norm_mul, mul_pow, poleLog, ite_eq_right (mul_ne_zero h₁ h₂), Real.log_mul h₁ h₂,
    poleLog, ite_eq_right h₂, add_comm (Real.log _), mul_add, WithBot.coe_add]

/-- Unit transitions give an equality in the extended reals, with an explicit
real correction that remains defined at every common pole. -/
theorem normalCrossing_units (h : ∀ i ∈ s, u i x ≠ 0 ∧ z' i x = u i x * z i x) :
    normalCrossing s α z' g' x = normalCrossing s α z g x +
      ↑((∑ i ∈ s, α i * Real.log (‖u i x‖ ^ 2)) + g' x - g x) := by
  have hs : (∑ i ∈ s, poleLog (α i) (‖z' i x‖ ^ 2)) =
      ∑ i ∈ s, (poleLog (α i) (‖z i x‖ ^ 2) + ↑(α i * Real.log (‖u i x‖ ^ 2))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(h i hi).2, poleLog_unit _ _ _ (h i hi).1]
  rw [normalCrossing, normalCrossing, hs, Finset.sum_add_distrib,
    ← WithBot.coe_sum, add_assoc, add_assoc, ← WithBot.coe_add, ← WithBot.coe_add,
    add_sub_cancel]

variable [TopologicalSpace X]

/-- Normal-crossing transition for (3.3). No division by a vanishing
coordinate and no subtraction of two infinite potentials is used. -/
theorem normalCrossing_diffAt (α : ι → ℝ)
    (h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContinuousAt (u i) y ∧
      u i y ≠ 0 ∧ z' i y = u i y * z i y)
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hg' : ∀ᶠ y in 𝓝 x, ContinuousAt g' y) :
    DiffAt (normalCrossing s α z' g') (normalCrossing s α z g) x := by
  refine ⟨fun y ↦ (∑ i ∈ s, α i * Real.log (‖u i y‖ ^ 2)) + g' y - g y, ?_, ?_⟩
  · filter_upwards [h, hg, hg'] with y hy hc hc'
    refine ContinuousAt.sub (ContinuousAt.add ?_ hc') hc
    apply tendsto_finsetSum
    intro i hi
    have hu := hy i hi
    exact (continuousAt_const.mul ((hu.1.norm.pow 2).log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.2.1)))).tendsto
  · filter_upwards [h] with y hy
    exact normalCrossing_units fun i hi ↦ (hy i hi).2

end KAWA.CT
