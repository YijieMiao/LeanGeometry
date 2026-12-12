module

public import LeanWorkspace.KAWA.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Maclaurin inequalities for the normalized polynomials on KAWA p. 63

Newton's inequalities follow by deleting two distinct coordinates and
applying the preceding inequality. The proof uses finite sums over index
sets, so repeated eigenvalues need no limiting argument.
-/

public section

namespace KAWA

open Finset

section Newton

variable {α : Type*} (x : α → ℝ)

private noncomputable def elem (s : Finset α) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

private theorem elem_zero (s : Finset α) : elem x s 0 = 1 := by simp [elem]

private theorem elem_nonneg (hx : ∀ i, 0 ≤ x i) (s : Finset α) (k : ℕ) :
    0 ≤ elem x s k :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hx i

variable [DecidableEq α]

private theorem elem_erase {s : Finset α} {i : α} (hi : i ∈ s) (k : ℕ) :
    elem x s (k + 1) = elem x (s.erase i) (k + 1) + x i * elem x (s.erase i) k := by
  simpa only [elem, insert_erase hi] using sum_products_insert x (notMem_erase i s) k

private theorem sum_elem_erase (s : Finset α) (k : ℕ) :
    ∑ i ∈ s, elem x (s.erase i) k = ((s.card : ℝ) - k) * elem x s k := by
  have he (i : α) : (s.erase i).powersetCard k = (s.powersetCard k).filter (i ∉ ·) := by
    ext t
    simp only [mem_powersetCard, subset_erase, mem_filter]
    tauto
  simp only [elem, he, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
  rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul, card_sdiff_of_subset hts,
    Nat.cast_sub (card_le_card hts), htk]

private theorem sum_mul_elem_erase (s : Finset α) (k : ℕ) :
    ∑ i ∈ s, x i * elem x (s.erase i) k = ((k : ℝ) + 1) * elem x s (k + 1) := by
  calc
    _ = ∑ i ∈ s, (elem x s (k + 1) - elem x (s.erase i) (k + 1)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [elem_erase x hi k, add_sub_cancel_left]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_elem_erase, Nat.cast_add_one]
      ring

omit [DecidableEq α] in
private theorem sum_cross_le (s : Finset α) (f g : α → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (x i - x j) * (f i * g j - f j * g i)) :
    (∑ i ∈ s, x i * g i) * (∑ i ∈ s, f i) ≤
      (∑ i ∈ s, x i * f i) * (∑ i ∈ s, g i) := by
  have hp : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (x i * f i * g j + x j * f j * g i - x i * g i * f j - x j * g j * f i) := by
    refine sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ ?_
    linarith only [h i hi j hj]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at hp
  linarith only [hp]

private theorem elem_newton (s : Finset α) (k : ℕ) (hk : k + 1 ≤ s.card) :
    ((k : ℝ) + 2) * (s.card - k : ℝ) * (elem x s k * elem x s (k + 2)) ≤
      ((k : ℝ) + 1) * ((s.card : ℝ) - (k + 1)) * elem x s (k + 1) ^ 2 := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k' ih =>
    suffices hp : (∑ i ∈ s, x i * elem x (s.erase i) (k' + 1)) *
        (∑ i ∈ s, elem x (s.erase i) k') ≤
        (∑ i ∈ s, x i * elem x (s.erase i) k') *
        (∑ i ∈ s, elem x (s.erase i) (k' + 1)) by
      simp only [sum_mul_elem_erase, sum_elem_erase, Nat.cast_add_one] at hp
      linarith only [hp]
    apply sum_cross_le x s (fun i ↦ elem x (s.erase i) k')
      (fun i ↦ elem x (s.erase i) (k' + 1))
    intro i hi j hj
    by_cases hij : i = j
    · simp only [hij, sub_self, zero_mul, le_refl]
    let t := (s.erase i).erase j
    have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hij, hi⟩
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have hswap : (s.erase j).erase i = t := by
      ext l
      simp only [t, mem_erase]
      tauto
    rw [elem_erase x hj' k', elem_erase x hi' k', hswap]
    cases k' with
    | zero =>
      simp only [elem_zero]
      linarith only [sq_nonneg (x i - x j)]
    | succ k =>
      have ht : k ≤ t.card := by
        dsimp only [t]
        rw [card_erase_of_mem hj', card_erase_of_mem hi]
        omega
      have hweak : 0 ≤ elem x t (k + 1) ^ 2 - elem x t k * elem x t (k + 2) := by
        rcases ht.eq_or_lt with he | ht
        · have hempty : elem x t (k + 2) = 0 := by
            simp [elem, show t.powersetCard (k + 2) = ∅ from powersetCard_eq_empty.mpr (by omega)]
          rw [hempty, mul_zero, sub_zero]
          exact sq_nonneg _
        have ht' : (k : ℝ) < t.card := by exact_mod_cast ht
        have hc : 0 < ((k : ℝ) + 2) * (t.card - k : ℝ) :=
          mul_pos (by positivity) (by linarith only [ht'])
        apply nonneg_of_mul_nonneg_right _ hc
        linarith only [ih k (by omega) t ht,
          mul_nonneg (show (0 : ℝ) ≤ (t.card : ℝ) + 1 by positivity)
            (sq_nonneg (elem x t (k + 1)))]
      rw [elem_erase x hj' k, elem_erase x hi' k, hswap]
      linarith only [mul_nonneg (sq_nonneg (x i - x j)) hweak]

end Newton

section Means

variable {n : ℕ} (x : Fin n → ℝ)

/-- Include the degree-zero coefficient only inside the induction. -/
private noncomputable def mean (k : ℕ) (_hk : k ≤ n) : ℝ :=
  elem x univ k / (n.choose k : ℝ)

private theorem mean_nonneg (hx : ∀ i, 0 ≤ x i) (k : ℕ) (hk : k ≤ n) :
    0 ≤ mean x k hk :=
  div_nonneg (elem_nonneg x hx univ k) (Nat.cast_nonneg _)

private theorem choose_step (k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (n.choose k : ℝ) * (n - k : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  simpa only [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add_one] using h

private theorem choose_coefficients (k : ℕ) (hk : k + 2 ≤ n) :
    ((k : ℝ) + 2) * (n - k : ℝ) *
      ((n.choose k : ℝ) * (n.choose (k + 2) : ℝ)) =
    ((k : ℝ) + 1) * ((n : ℝ) - (k + 1)) * (n.choose (k + 1) : ℝ) ^ 2 := by
  have h₁ := choose_step k (n := n) (by omega)
  have h₂ := choose_step (k + 1) (n := n) (by omega)
  rw [Nat.cast_add_one] at h₂
  calc
    _ = (n.choose (k + 2) * ((k + 1 : ℝ) + 1)) *
        ((n.choose k : ℝ) * (n - k : ℝ)) := by ring
    _ = _ := by rw [← h₁, h₂]; ring

private theorem mean_newton (k : ℕ) (hk : k + 2 ≤ n) :
    mean x k (by omega) * mean x (k + 2) hk ≤ mean x (k + 1) (by omega) ^ 2 := by
  have h0 : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 : (0 : ℝ) < n.choose (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2 : (0 : ℝ) < n.choose (k + 2) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hc : 0 < ((k : ℝ) + 2) * (n - k : ℝ) :=
    mul_pos (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
  have he := elem_newton x univ k (by rw [card_univ, Fintype.card_fin]; omega)
  rw [card_univ, Fintype.card_fin] at he
  rw [mean, mean, mean, div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc, mul_left_comm _ (elem x univ (k + 1) ^ 2), choose_coefficients k hk]
  simpa only [← mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right he (sq_nonneg ((n.choose (k + 1) : ℝ)))

/-- Newton's inequality for the normalized elementary symmetric polynomials. -/
theorem normalizedESymm_newton {k : ℕ} (hk : 0 < k) (hkn : k + 2 ≤ n) :
    normalizedESymm x k hk (by omega) * normalizedESymm x (k + 2) (by omega) hkn ≤
      normalizedESymm x (k + 1) (by omega) (by omega) ^ 2 :=
  mean_newton x k hkn

private theorem mean_pos_of_larger_pos (hx : ∀ i, 0 ≤ x i)
    {k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n) (hl : 0 < mean x l hln) :
    0 < mean x k (hkl.trans hln) := by
  have hpos : 0 < elem x univ l :=
    lt_of_not_ge fun hle ↦ (not_le.mpr hl) (div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _))
  obtain ⟨s, hs, hprod⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq
    (hkl.trans (mem_powersetCard.mp hs).2.ge)
  apply div_pos _ (Nat.cast_pos.mpr (Nat.choose_pos (hkl.trans hln)))
  apply sum_pos' (fun _ _ ↦ prod_nonneg fun i _ ↦ hx i)
  refine ⟨t, mem_powersetCard.mpr ⟨subset_univ _, ht⟩, prod_pos fun i hi ↦ ?_⟩
  exact (hx i).lt_of_ne' fun h ↦ hprod (prod_eq_zero (hts hi) h)

private theorem mean_pow_succ (hx : ∀ i, 0 ≤ x i) (k : ℕ) (hk : k + 1 ≤ n) :
    mean x (k + 1) hk ^ k ≤ mean x k (by omega) ^ (k + 1) := by
  induction k with
  | zero => simp [mean, elem_zero]
  | succ k ih =>
    rcases (mean_nonneg x hx (k + 2) hk).eq_or_lt with hz | hp
    · rw [← hz, zero_pow (Nat.succ_ne_zero _)]
      exact pow_nonneg (mean_nonneg x hx _ _) _
    have hk' : k + 1 ≤ n := by omega
    have hpp := mean_pos_of_larger_pos x hx (show k ≤ k + 2 by omega) hk hp
    apply le_of_mul_le_mul_left _ (pow_pos hpp (k + 1))
    rw [← mul_pow]
    calc
      _ ≤ (mean x (k + 1) hk' ^ 2) ^ (k + 1) :=
        pow_le_pow_left₀ (mul_nonneg hpp.le hp.le) (mean_newton x k hk) _
      _ = mean x (k + 1) hk' ^ k * mean x (k + 1) hk' ^ (k + 2) := by
        rw [← pow_mul, ← pow_add, show 2 * (k + 1) = k + (k + 2) by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ih hk') (pow_nonneg (mean_nonneg x hx _ _) _)

/-- Nonnegativity of a normalized elementary symmetric polynomial. -/
theorem normalizedESymm_nonneg (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    0 ≤ normalizedESymm x k hk hkn :=
  mean_nonneg x hx k hkn

private theorem mean_root_succ (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : 0 < k) (hkn : k + 1 ≤ n) :
    mean x (k + 1) hkn ^ ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      mean x k (by omega) ^ (k : ℝ)⁻¹ := by
  have h0 := mean_nonneg x hx (k + 1) hkn
  have h1 := mean_nonneg x hx k (by omega)
  apply le_of_pow_le_pow_left₀ (Nat.mul_ne_zero (Nat.succ_ne_zero k) hk.ne')
    (Real.rpow_nonneg h1 _)
  rw [pow_mul, Real.rpow_inv_natCast_pow h0 (Nat.succ_ne_zero k), mul_comm (k + 1),
    pow_mul, Real.rpow_inv_natCast_pow h1 hk.ne']
  exact mean_pow_succ x hx k hkn

/-- Maclaurin's inequalities, with both endpoints and every intermediate pair. -/
theorem normalizedESymm_root_antitone (hx : ∀ i, 0 ≤ x i)
    {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hln : l ≤ n) :
    normalizedESymm x l (hk.trans_le hkl) hln ^ (l : ℝ)⁻¹ ≤
      normalizedESymm x k hk (hkl.trans hln) ^ (k : ℝ)⁻¹ := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    exact (mean_root_succ x hx (hk.trans_le hkl) hln).trans (ih (by omega))

/-- Maclaurin's estimate by the arithmetic mean, with no restriction on rank. -/
theorem normalizedESymm_le_pow (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    normalizedESymm x k hk hkn ≤ normalizedESymm x 1 (by decide) (hk.trans_le hkn) ^ k := by
  have h := normalizedESymm_root_antitone x hx (Nat.one_pos) hk hkn
  rw [Nat.cast_one, inv_one, Real.rpow_one] at h
  have h0 := normalizedESymm_nonneg x hx hk hkn
  simpa only [Real.rpow_inv_natCast_pow h0 hk.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h k

end Means

end KAWA
