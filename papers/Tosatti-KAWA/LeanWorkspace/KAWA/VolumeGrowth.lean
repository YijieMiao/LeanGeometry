module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Order.Polynomial

/-! # Polynomial estimates for KAWA §6.2, pp. 78–79

These are statements about polynomials. Identifying a geometric volume with a polynomial,
its degree with the Kodaira dimension and its coefficients with intersection numbers are
separate problems. The printed upper bound at time zero cannot hold for a positive
initial value and a positive exponent.
-/

public section

namespace KAWA.VolumeGrowth
open Finset Filter Polynomial

/-- A real polynomial bounded on both sides on the nonnegative half-line is constant. -/
theorem eq_C_of_bounded (p : ℝ[X]) {L U : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → L ≤ p.eval t ∧ p.eval t ≤ U) :
    p = C (p.coeff 0) := by
  apply eq_C_of_degree_le_zero
  apply isBoundedUnder_abs_atTop_iff.mp
  apply isBoundedUnder_of_eventually_le (a := max U (-L))
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    abs_le'.mpr ⟨(h t ht).2.trans (le_max_left _ _),
      (neg_le_neg (h t ht).1).trans (le_max_right _ _)⟩

variable {d : ℕ} {a : ℕ → ℝ}

/-- All positive-degree coefficients vanish under two-sided bounds, even for signed
coefficients. Only nonnegativity of the values is needed if the lower bound is zero. -/
theorem coeff_eq_zero_of_bounded {L U : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      L ≤ ∑ k ∈ range (d + 1), a k * t ^ k ∧ (∑ k ∈ range (d + 1), a k * t ^ k) ≤ U)
    {j : ℕ} (hj : 0 < j) (hjd : j ≤ d) : a j = 0 := by
  let p := ∑ k ∈ range (d + 1), C (a k) * X ^ k
  have he : p = C (p.coeff 0) := by
    apply eq_C_of_bounded p (L := L) (U := U)
    intro t ht
    simpa only [p, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X] using h t ht
  have hc : p.coeff j = a j := by
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range_succ_iff,
      ite_eq_left hjd]
  rw [← hc, he, coeff_C, ite_eq_right hj.ne']

/-- The first mixed term in a bounded nonnegative binomial expansion vanishes.
Here `b` permits any positive scale, including the factor `2π` in TeX line 2600.
No sign hypothesis on the individual mixed terms is necessary. -/
theorem first_mixed_eq_zero {n : ℕ} (hn : 0 < n) {b M : ℝ} (hb : 0 < b) (s : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * b ^ k * s k * t ^ k ∧
      (∑ k ∈ range (n + 1), (n.choose k : ℝ) * b ^ k * s k * t ^ k) ≤ M) :
    s 1 = 0 := by
  have h1 := coeff_eq_zero_of_bounded (d := n)
    (a := fun k ↦ (n.choose k : ℝ) * b ^ k * s k) h Nat.one_pos hn
  rw [Nat.choose_one_right, pow_one] at h1
  exact (mul_eq_zero.mp h1).resolve_left (mul_pos (Nat.cast_pos.mpr hn) hb).ne'

/-- A nonnegative-coefficient polynomial is bounded above precisely when all terms
of positive degree vanish. In particular this detects the first mixed coefficient. -/
theorem bounded_iff (ha : ∀ i ≤ d, 0 ≤ a i) :
    (∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → (∑ k ∈ range (d + 1), a k * t ^ k) ≤ M) ↔
    ∀ j, 0 < j → j ≤ d → a j = 0 := by
  constructor
  · rintro ⟨M, _, hM⟩ j hj hjd
    apply coeff_eq_zero_of_bounded (L := 0) (U := M) _ hj hjd
    exact fun t ht ↦ ⟨sum_nonneg (fun k hk ↦
      mul_nonneg (ha k (mem_range_succ_iff.mp hk)) (pow_nonneg ht k)), hM t ht⟩
  · intro h
    refine ⟨max 1 (a 0), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t _ ↦ ?_⟩
    rw [sum_eq_single_of_mem 0 (mem_range_succ_iff.mpr (Nat.zero_le d)), pow_zero, mul_one]
    · exact le_max_right _ _
    · intro i hi hne
      rw [h i (Nat.pos_of_ne_zero hne) (mem_range_succ_iff.mp hi), zero_mul]

/-- The endpoint obstruction in (6.1) uses only the positive initial value. -/
theorem not_upper_bound_at_zero {v : ℝ → ℝ} (hv : 0 < v 0) (hd : 0 < d) :
    ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → v t ≤ M * t ^ d := by
  rintro ⟨M, h⟩
  have hh := h 0 le_rfl
  rw [zero_pow hd.ne', mul_zero] at hh
  exact hv.not_ge hh

/-- In particular the two-sided estimate fails at zero for every polynomial
with positive constant term and any strictly positive proposed exponent. -/
theorem not_two_sided_pow_bound {m : ℕ} (h₀ : 0 < a 0) (hd : 0 < d) :
    ¬ ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      M⁻¹ * t ^ d ≤ ∑ k ∈ range (m + 1), a k * t ^ k ∧
      (∑ k ∈ range (m + 1), a k * t ^ k) ≤ M * t ^ d := by
  rintro ⟨M, _, h⟩
  apply not_upper_bound_at_zero (v := fun t ↦ ∑ k ∈ range (m + 1), a k * t ^ k) _
    hd ⟨M, fun t ht ↦ (h t ht).2⟩
  rw [sum_eq_single_of_mem 0 (mem_range_succ_iff.mpr (Nat.zero_le m)), pow_zero, mul_one]
  · exact h₀
  · intro i _ hne
    rw [zero_pow hne, mul_zero]

private theorem sum_le_mul_pow (ha : ∀ i ≤ d, 0 ≤ a i) {t r M : ℝ}
    (ht : 0 ≤ t) (htr : t ≤ r) (hr : 1 ≤ r) (hM : ∑ k ∈ range (d + 1), a k ≤ M) :
    (∑ k ∈ range (d + 1), a k * t ^ k) ≤ M * r ^ d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (pow_nonneg (zero_le_one.trans hr) d))
  rw [sum_mul]
  refine sum_le_sum fun k hk ↦ ?_
  have hkd := mem_range_succ_iff.mp hk
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ ht htr k).trans (pow_le_pow_right₀ hr hkd)) (ha k hkd)

/-- An explicit estimate for the remainder after taking out the leading term,
as in TeX line 2583. At degree zero the sum in the upper bound is empty. -/
theorem remainder_le (ha : ∀ i ≤ d, 0 ≤ a i) {t : ℝ} (ht : 1 ≤ t) :
    let r := (∑ k ∈ range (d + 1), a k * t ^ k) - a d * t ^ d
    0 ≤ r ∧ r ≤ (∑ k ∈ range d, a k) * t ^ (d - 1) := by
  dsimp only
  rw [sum_range_succ, add_sub_cancel_right, sum_mul]
  have ht' := zero_le_one.trans ht
  constructor
  · exact sum_nonneg fun k hk ↦
      mul_nonneg (ha k (mem_range.mp hk).le) (pow_nonneg ht' k)
  · refine sum_le_sum fun k hk ↦ ?_
    have hkd := mem_range.mp hk
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_sub_one_of_lt hkd))
      (ha k hkd.le)

/-- One explicit constant works in both repaired ranges of (6.1), including degree zero.
The two-sided estimate with the shift holds for every nonnegative time. The estimate
without the shift holds starting at time one. -/
theorem two_sided_growth (ha : ∀ i ≤ d, 0 ≤ a i) (h₀ : 0 < a 0) (hd : 0 < a d) :
    let M := max (∑ k ∈ range (d + 1), a k) (2 ^ d / min (a 0) (a d))
    0 < M ∧
      (∀ t : ℝ, 0 ≤ t →
        M⁻¹ * (1 + t) ^ d ≤ ∑ k ∈ range (d + 1), a k * t ^ k ∧
        (∑ k ∈ range (d + 1), a k * t ^ k) ≤ M * (1 + t) ^ d) ∧
      (∀ t : ℝ, 1 ≤ t →
        M⁻¹ * t ^ d ≤ ∑ k ∈ range (d + 1), a k * t ^ k ∧
        (∑ k ∈ range (d + 1), a k * t ^ k) ≤ M * t ^ d) := by
  intro M
  have hm : 0 < min (a 0) (a d) := lt_min h₀ hd
  have hpos : 0 < M := lt_of_lt_of_le (div_pos (pow_pos zero_lt_two d) hm) (le_max_right _ _)
  have hs : ∑ k ∈ range (d + 1), a k ≤ M := le_max_left _ _
  have hl : (2 : ℝ) ^ d ≤ M * min (a 0) (a d) :=
    (div_le_iff₀ hm).mp (le_max_right _ _)
  have lower (t : ℝ) (ht : 0 ≤ t) :
      M⁻¹ * (1 + t) ^ d ≤ ∑ k ∈ range (d + 1), a k * t ^ k := by
    rw [inv_mul_le_iff₀ hpos]
    have hn (i : ℕ) (hi : i ∈ range (d + 1)) : 0 ≤ a i * t ^ i :=
      mul_nonneg (ha i (mem_range_succ_iff.mp hi)) (pow_nonneg ht i)
    rcases le_total t 1 with h | h
    · have hc := single_le_sum hn (mem_range_succ_iff.mpr (Nat.zero_le d))
      rw [pow_zero, mul_one] at hc
      calc
        (1 + t) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (add_nonneg zero_le_one ht)
          ((add_le_add_right h 1).trans_eq one_add_one_eq_two) d
        _ ≤ M * min (a 0) (a d) := hl
        _ ≤ _ := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hc) hpos.le
    · calc
        (1 + t) ^ d ≤ (2 * t) ^ d := pow_le_pow_left₀ (add_nonneg zero_le_one ht)
          ((add_le_add_left h t).trans_eq (two_mul t).symm) d
        _ = 2 ^ d * t ^ d := mul_pow _ _ _
        _ ≤ (M * min (a 0) (a d)) * t ^ d := mul_le_mul_of_nonneg_right hl (pow_nonneg ht d)
        _ ≤ M * (a d * t ^ d) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg ht d)) hpos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (single_le_sum hn (mem_range_succ_iff.mpr le_rfl)) hpos.le
  refine ⟨hpos, ?_, ?_⟩
  · intro t ht
    exact ⟨lower t ht, sum_le_mul_pow ha ht (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right ht) hs⟩
  · intro t ht
    have ht' := zero_le_one.trans ht
    exact ⟨(mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht' (le_add_of_nonneg_left zero_le_one) d)
      (inv_nonneg.mpr hpos.le)).trans (lower t ht'), sum_le_mul_pow ha ht' le_rfl ht hs⟩

end KAWA.VolumeGrowth
