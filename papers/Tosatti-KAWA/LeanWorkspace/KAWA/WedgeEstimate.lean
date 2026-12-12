module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The normalized rank-`m` product in the proof of KAWA Lemma 5.13

In a unitary eigenbasis the pullback has `m` positive eigenvalues and
`n - m` zero eigenvalues. These lemmas concern the resulting scalar
expressions. The printed exponent on p. 59 fails for a rank-one form
in complex dimension three.
-/

public section

namespace KAWA

open Finset

/-- Lower bound on the binomial coefficient used to normalize the exterior power. -/
theorem pow_div_le_choose {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ((n : ℝ) / m) ^ m ≤ (n.choose m : ℝ) := by
  induction m generalizing n with
  | zero => exact False.elim ((lt_irrefl _) hm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hmn)
    | succ n =>
      by_cases hm0 : m = 0
      · subst m
        simp
      have hmn' : m ≤ n := Nat.le_of_succ_le_succ hmn
      have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hratio : ((n.succ : ℝ) / m.succ) ≤ (n : ℝ) / m := by
        rw [div_le_div_iff₀ (by positivity) hm']
        push_cast
        linarith only [show (m : ℝ) ≤ n by exact_mod_cast hmn']
      rw [pow_succ']
      calc
        _ ≤ ((n.succ : ℝ) / m.succ) * (n.choose m : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) hratio _).trans (ih (Nat.pos_of_ne_zero hm0) hmn'))
            (by positivity)
        _ = _ := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
          exact_mod_cast Nat.add_one_mul_choose_eq n m

/-- For `m` nonnegative eigenvalues padded by `n - m` zeros, the normalized
degree-`m` product is bounded by the `m`th power of the normalized trace. -/
theorem normalized_product_le_trace_pow {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) / (n.choose m : ℝ) ≤ ((∑ i, x i) / (n : ℝ)) ^ m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmn)
  have hprod : 0 ≤ ∏ i, x i := prod_nonneg fun i _ ↦ hx i
  have hsum : 0 ≤ ∑ i, x i := sum_nonneg fun i _ ↦ hx i
  have hw : 0 < ∑ _i : Fin m, (1 : ℝ) := by simpa using hm'
  have ham := Real.geom_mean_le_arith_mean univ (fun _ : Fin m ↦ 1) x
    (fun _ _ ↦ zero_le_one) hw (fun i _ ↦ hx i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at ham
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hmn))).mpr
  calc
    ∏ i, x i = ((∏ i, x i) ^ (m : ℝ)⁻¹) ^ m :=
      (Real.rpow_inv_natCast_pow hprod hm.ne').symm
    _ ≤ ((∑ i, x i) / (m : ℝ)) ^ m :=
      pow_le_pow_left₀ (Real.rpow_nonneg hprod _) ham _
    _ = ((∑ i, x i) / (n : ℝ)) ^ m * ((n : ℝ) / m) ^ m := by
      rw [← mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_div_le_choose hm hmn) (by positivity)

/-- The nonzero spectrum `(1)` in dimension three gives `1/3 > (1/3)^2`. -/
theorem printed_wedge_exponent_counterexample :
    let x : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, 0 < x i) ∧
      ¬ (∏ i, x i) / (Nat.choose 3 1 : ℝ) ≤ ((∑ i, x i) / (3 : ℝ)) ^ (3 - 1 : ℕ) := by
  norm_num

end KAWA
