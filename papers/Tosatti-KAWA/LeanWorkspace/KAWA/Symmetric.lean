module

public import LeanWorkspace.KAWA.HilbertSchmidt
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalized elementary symmetric polynomials in KAWA Lemma 5.18

Each monomial is indexed by its set of distinct indices. The second
Newton identity follows by inserting one index at a time.
-/

public section

namespace KAWA

open Finset
open scoped Matrix.Norms.Frobenius

/-- The polynomial `Sₖ` from p. 63, evaluated on a real spectrum in dimension `n`. -/
@[expose] noncomputable def normalizedESymm {n : ℕ} (x : Fin n → ℝ)
    (k : ℕ) (_hk : 0 < k) (_hkn : k ≤ n) : ℝ :=
  (∑ s ∈ univ.powersetCard k, ∏ i ∈ s, x i) / (n.choose k : ℝ)

/-- The first normalized polynomial is the arithmetic mean. -/
theorem normalizedESymm_one {n : ℕ} (x : Fin n → ℝ) (hn : 1 ≤ n) :
    normalizedESymm x 1 (by decide) hn = (∑ i, x i) / n := by
  simp [normalizedESymm, powersetCard_one]

/-- At the top degree the normalizing coefficient is one. -/
theorem normalizedESymm_top {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) :
    normalizedESymm x n hn le_rfl = ∏ i, x i := by
  have h : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [normalizedESymm, h]

/-- Separate the monomials containing the newly inserted index. -/
theorem sum_products_insert {α : Type*} [DecidableEq α] (x : α → ℝ)
    {s : Finset α} {a : α} (ha : a ∉ s) (k : ℕ) :
    (∑ t ∈ (insert a s).powersetCard (k + 1), ∏ i ∈ t, x i) =
      (∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, x i) +
        x a * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i) := by
  have hnot {t : Finset α} {j : ℕ} (ht : t ∈ s.powersetCard j) : a ∉ t :=
    fun hat ↦ ha ((mem_powersetCard.mp ht).1 hat)
  have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact hnot ht (mem_insert_self _ _)
  have hinj : Set.InjOn (fun t : Finset α ↦ insert a t) (s.powersetCard k : Set (Finset α)) := by
    intro u hu v hv huv
    simpa only [erase_insert (hnot hu), erase_insert (hnot hv)] using
      congrArg (fun t : Finset α ↦ t.erase a) huv
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image hinj, mul_sum]
  congr 1
  exact sum_congr rfl fun _ ht ↦ prod_insert (hnot ht)

/-- The second Newton identity, without denominators. -/
theorem sum_sq_add_twice_pairs {α : Type*} (x : α → ℝ) (s : Finset α) :
    (∑ i ∈ s, x i ^ 2) + 2 * (∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i) =
      (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (∅ : Finset α).powersetCard 2 = ∅ from powersetCard_eq_empty.mpr (by simp)]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_products_insert x ha 1]
    simp only [powersetCard_one, sum_map, Function.Embedding.coeFn_mk, prod_singleton]
    linarith only [ih]

/-- Exact expression for the squared deviations in terms of `S₁` and `S₂`. -/
theorem sum_sq_sub_one_eq_normalizedESymm {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    let s₁ := normalizedESymm x 1 (by decide) (by omega)
    let s₂ := normalizedESymm x 2 (by decide) hn
    ∑ i, (x i - 1) ^ 2 =
      (n : ℝ) ^ 2 * s₁ ^ 2 - 2 * n * s₁ - n * ((n : ℝ) - 1) * s₂ + n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (n : ℝ) ≠ 0 := (zero_lt_one.trans hn').ne'
  have h₂ : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr hn').ne'
  have hs : (n : ℝ) * normalizedESymm x 1 (by decide) (by omega) = ∑ i, x i := by
    rw [normalizedESymm_one, mul_div_cancel₀ _ h₁]
  have ht : (n : ℝ) * (n - 1 : ℝ) * normalizedESymm x 2 (by decide) hn =
      2 * (∑ t ∈ univ.powersetCard 2, ∏ i ∈ t, x i) := by
    rw [normalizedESymm, Nat.cast_choose_two]
    field_simp
  dsimp only
  simp only [sub_sq, mul_one, one_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_pow, mul_assoc 2, hs, ht]
  linarith only [sum_sq_add_twice_pairs x univ]

/-- Hilbert–Schmidt identity from p. 63, valid for any Hermitian matrix of order ≥ 2. -/
theorem frobenius_sub_one_sq_eq_normalizedESymm {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    let s₁ := normalizedESymm hA.eigenvalues 1 (by decide) (by omega)
    let s₂ := normalizedESymm hA.eigenvalues 2 (by decide) hn
    ‖A - 1‖ ^ 2 =
      (n : ℝ) ^ 2 * s₁ ^ 2 - 2 * n * s₁ - n * ((n : ℝ) - 1) * s₂ + n := by
  rw [frobenius_sub_one_sq_eq A hA]
  exact sum_sq_sub_one_eq_normalizedESymm hn hA.eigenvalues

end KAWA
