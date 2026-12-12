module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic forms and winding for the proposed counterexample to Theorem 5.23

These estimates concern displacement vectors on the universal cover of the
unit square torus. The pullback of the base metric is the square of the first
coordinate. Integer changes of lift can reduce the cost of *every* displacement.
-/

public section

namespace KAWA

open Filter Topology

/-- The squared length of a displacement in the sheared flat metric. -/
@[expose] noncomputable def torusForm (a : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 + a * v.2) ^ 2 + a ^ 4 * v.2 ^ 2

theorem torusForm_pos {a : ℝ} (ha : 0 < a) {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < torusForm a v := by
  by_cases h : v.2 = 0
  · have h₁ : v.1 ≠ 0 := fun h₁ ↦ hv (Prod.ext h₁ h)
    simpa only [torusForm, h, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      using sq_pos_of_ne_zero h₁
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (pow_pos ha 4) (sq_pos_of_ne_zero h))

/-- Uniform quadratic form estimate with respect to the Euclidean metric. -/
theorem abs_torusForm_sub_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (v : ℝ × ℝ) :
    |torusForm a v - v.1 ^ 2| ≤ 3 * a * (v.1 ^ 2 + v.2 ^ 2) := by
  have he : (a ^ 2 + a ^ 4) * v.2 ^ 2 ≤ (a + a) * v.2 ^ 2 :=
    mul_le_mul_of_nonneg_right
      (add_le_add (pow_le_of_le_one ha.le ha' (by decide))
        (pow_le_of_le_one ha.le ha' (by decide))) (sq_nonneg _)
  have h₁ := mul_nonneg ha.le (sq_nonneg v.1)
  unfold torusForm
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg ha.le (sq_nonneg (v.1 + v.2)), h₁,
      mul_nonneg ha.le (sq_nonneg v.2),
      mul_nonneg (sq_nonneg a) (sq_nonneg v.2),
      mul_nonneg (pow_nonneg ha.le 4) (sq_nonneg v.2)]
  · linarith only [mul_nonneg ha.le (sq_nonneg (v.1 - v.2)), he, h₁]

private theorem exists_add_int_le_half (x : ℝ) : ∃ k : ℤ, |x + k| ≤ 1 / 2 := by
  refine ⟨-round x, ?_⟩
  rw [Int.cast_neg, ← sub_eq_add_neg]
  exact abs_sub_round x

/-- Choose a lift winding sufficiently many times around the second circle. -/
theorem exists_torusForm_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (x y : ℝ) :
    ∃ k l : ℤ, torusForm a (x + k, y + l) ≤ 2 * a ^ 2 := by
  obtain ⟨k, hk⟩ := exists_add_int_le_half x
  obtain ⟨l, hl⟩ := exists_add_int_le_half ((x + k) / a + y)
  refine ⟨k, l, ?_⟩
  have hfirst : |x + k + a * (y + l)| ≤ a * (1 / 2) := by
    have heq : x + k + a * (y + l) = a * ((x + k) / a + y + l) := by
      rw [add_assoc ((x + k) / a), mul_add a (_ / a), mul_div_cancel₀ _ ha.ne']
    rw [heq, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hl ha.le
  have hsecond : |a * (y + l)| ≤ 1 := by
    have h := abs_sub (x + k + a * (y + l)) (x + k)
    rw [add_sub_cancel_left] at h
    linarith only [h, hk, hfirst, ha']
  have hsq₁ : (x + k + a * (y + l)) ^ 2 ≤ a ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos ha]; linarith only [hfirst, ha])
  have hsq₂ : (a * (y + l)) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq.mpr (by rw [abs_one]; exact hsecond)
  dsimp only [torusForm]
  linarith only [hsq₁, mul_le_mul_of_nonneg_left hsq₂ (sq_nonneg a)]

/-- For the same time parameter, the quadratic forms converge uniformly on
the unit ball and all displacements have representatives of vanishing cost. -/
theorem eventually_torusForm_estimates {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      (∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 →
        |torusForm (1 / (1 + t)) v - v.1 ^ 2| < ε) ∧
      (∀ x y : ℝ, ∃ k l : ℤ, torusForm (1 / (1 + t)) (x + k, y + l) < ε ^ 2) := by
  have ht : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) := by
    simpa only [one_mul, one_div, add_comm] using
      tendsto_mul_add_inv_atTop_nhds_zero 1 1 one_ne_zero
  have hu : Tendsto (fun t : ℝ ↦ 3 * (1 / (1 + t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 3
  have hw : Tendsto (fun t : ℝ ↦ 2 * (1 / (1 + t)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (ht.pow 2).const_mul 2
  filter_upwards [eventually_ge_atTop 0, (tendsto_order.mp hu).2 ε hε,
    (tendsto_order.mp hw).2 (ε ^ 2) (pow_pos hε 2)] with t ht₀ hu' hw'
  have ha : 0 < 1 / (1 + t) := by positivity
  have ha' : 1 / (1 + t) ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right ht₀)
  constructor
  · intro v hv
    exact lt_of_le_of_lt ((abs_torusForm_sub_le ha ha' v).trans
      (mul_le_of_le_one_right (by positivity) hv)) hu'
  · intro x y
    obtain ⟨k, l, h⟩ := exists_torusForm_le ha ha' x y
    exact ⟨k, l, lt_of_le_of_lt h hw'⟩

end KAWA
