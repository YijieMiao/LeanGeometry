module

public import LeanWorkspace.KAWA.Symmetric
import LeanWorkspace.KAWA.WedgeEstimate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! # The full spectrum in the calculation on KAWA p. 59

The normalized elementary symmetric mean is evaluated on all `n`
coordinates. Zero eigenvalues are included in the sum and in the ambient
dimension appearing in the normalization.
-/

public section

namespace KAWA

open Finset

/-- Only one `m`-fold product can survive when all nonzero entries lie in `s`. -/
theorem normalizedESymm_of_support_subset {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (x : Fin n → ℝ) {s : Finset (Fin n)} (hs : s.card = m)
    (hx : ∀ i, i ∉ s → x i = 0) :
    normalizedESymm x m hm hmn = (∏ i ∈ s, x i) / (n.choose m : ℝ) := by
  unfold normalizedESymm
  have hmem : s ∈ (univ : Finset (Fin n)).powersetCard m :=
    mem_powersetCard.mpr ⟨subset_univ s, hs⟩
  rw [sum_eq_single_of_mem s hmem]
  intro t ht hne
  have hns : ¬ t ⊆ s :=
    fun hsub ↦ hne (eq_of_subset_of_card_le hsub (hs.trans (mem_powersetCard.mp ht).2.symm).le)
  obtain ⟨i, hi, his⟩ := not_subset.mp hns
  exact prod_eq_zero hi (hx i his)

/-- In complex dimension `n` for a nonnegative spectrum of rank at most `m`,
the normalized degree-`m` sum is bounded by the `m`th power of the first mean. -/
theorem normalizedESymm_le_pow_of_support_card_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hrank : (univ.filter fun i ↦ x i ≠ 0).card ≤ m) :
    normalizedESymm x m hm hmn ≤
      normalizedESymm x 1 (by decide) (hm.trans_le hmn) ^ m := by
  obtain ⟨s, hsub, hs⟩ := exists_superset_card_eq hrank (by simpa using hmn)
  have hzero : ∀ i, i ∉ s → x i = 0 :=
    fun i hi ↦ by_contra fun h ↦ hi (hsub (mem_filter.mpr ⟨mem_univ _, h⟩))
  rw [normalizedESymm_of_support_subset hm hmn x hs hzero, normalizedESymm_one,
    ← sum_subset (subset_univ s) (fun i _ hi ↦ hzero i hi)]
  let e := (Finset.equivFinOfCardEq hs).symm
  have h := normalized_product_le_trace_pow hm hmn
    (fun i ↦ x (e i)) (fun i ↦ hx _)
  rw [e.prod_comp (fun i ↦ x i), e.sum_comp (fun i ↦ x i),
    prod_coe_sort, sum_coe_sort] at h
  exact h

/-- For the relative spectrum `(1,0,0)` the printed estimate would give
`1/3 ≤ 1/9`. This is a failure in the proof of Lemma 5.13. -/
theorem normalizedESymm_printed_exponent_counterexample :
    let x : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (∀ i, 0 ≤ x i) ∧ (univ.filter fun i ↦ x i ≠ 0).card = 1 ∧
      ¬ normalizedESymm x 1 (by decide) (by decide) ≤
        normalizedESymm x 1 (by decide) (by decide) ^ (3 - 1 : ℕ) := by
  dsimp only
  norm_num [normalizedESymm_one, Finset.filter_eq']
  intro i
  split <;> simp

end KAWA
