module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The eigenvalue estimate in Lemma 5.18 (p. 63)

AM–GM on the square roots gives a lower bound for their sum. Expanding the
squared distance from the all-ones vector then gives a bound linear in ε.
-/

public section

namespace KAWA

open Finset Real

/-- The determinant bound controls the arithmetic mean of the square roots. -/
private theorem sum_sqrt_ge {n : ℕ} (x : Fin n → ℝ) (ε : ℝ)
    (hx : ∀ i, 0 < x i) (hε : 0 < ε) (hε' : ε < 1) (hp : 1 - ε ≤ ∏ i, x i) :
    (1 - ε) * n ≤ ∑ i, √(x i) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hprod : 1 - ε ≤ ∏ i, √(x i) := by
    rw [← Real.sqrt_prod univ (x := x) (fun i _ ↦ (hx i).le)]
    exact Real.le_sqrt_of_sq_le (le_trans (by nlinarith only [hε, hε']) hp)
  have hw : 0 < ∑ _i : Fin n, (1 : ℝ) := by simpa using hn'
  have ham := Real.geom_mean_le_arith_mean univ (fun _ : Fin n ↦ 1) (fun i ↦ √(x i))
    (fun _ _ ↦ zero_le_one) hw (fun _ _ ↦ Real.sqrt_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at ham
  apply (le_div_iff₀ hn').mp
  calc
    1 - ε = (1 - ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 - ε) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hε') (sub_le_self _ hε.le)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)))
    _ ≤ (∏ i, √(x i)) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (sub_nonneg.mpr hε'.le) hprod (inv_nonneg.mpr hn'.le)
    _ ≤ _ := ham

/-- Quantitative trace–determinant estimate for a list of positive eigenvalues. -/
theorem sum_sq_sub_one_le {n : ℕ} (x : Fin n → ℝ) (ε : ℝ)
    (hx : ∀ i, 0 < x i) (hε : 0 < ε) (hε' : ε < 1)
    (hs : ∑ i, x i ≤ (n : ℝ) + ε) (hp : 1 - ε ≤ ∏ i, x i) :
    ∑ i, (x i - 1)^2 ≤ (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 1) * ε := by
  have hroot : ∑ i, (√(x i) - 1)^2 ≤ (2 * (n : ℝ) + 1) * ε := by
    calc
      _ = ∑ i, (x i - 2 * √(x i) + 1) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sub_sq, Real.sq_sqrt (hx i).le, mul_one, one_pow]
      _ = ∑ i, x i - 2 * ∑ i, √(x i) + n := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ _ := by linarith only [hs, sum_sqrt_ge x ε hx hε hε' hp]
  rw [mul_assoc (2 * (n : ℝ) + 4)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hroot (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' : x i ≤ (n : ℝ) + ε := le_trans (single_le_sum (fun j _ ↦ (hx j).le) hi) hs
  have hi'' : (√(x i) + 1)^2 ≤ 2 * (n : ℝ) + 4 := by
    nlinarith only [sq_nonneg (√(x i) - 1), Real.sq_sqrt (hx i).le, hi', hε']
  have hfactor : x i - 1 = (√(x i) + 1) * (√(x i) - 1) := by
    rw [← sq_sub_sq, Real.sq_sqrt (hx i).le, one_pow]
  rw [hfactor, mul_pow]
  exact mul_le_mul_of_nonneg_right hi'' (sq_nonneg _)

end KAWA
