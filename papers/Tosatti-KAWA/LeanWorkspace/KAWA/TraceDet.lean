module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Factorial.Basic
import LeanWorkspace.KAWA.Symmetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The trace and volume estimate on KAWA p. 41

The relative matrix estimate has the correct exponent. The scalar
expansion immediately below it in the lecture notes omits that exponent.
Counting squarefree terms of a power gives the corrected inequality.
-/

public section

namespace KAWA

open Finset Matrix Unitary
open scoped ComplexOrder

private theorem binomial_two_terms (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    y ^ (k + 1) + ((k : ℝ) + 1) * x * y ^ k ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ (x + y), Nat.cast_add_one]
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ y] at h
    rw [pow_succ y, pow_succ y]
    linarith only [h,
      show 0 ≤ ((k : ℝ) + 1) * x ^ 2 * y ^ k by positivity]

private theorem factorial_mul_products_le {α : Type*} (x : α → ℝ) (hx : ∀ i, 0 ≤ x i)
    (s : Finset α) (k : ℕ) :
    (k.factorial : ℝ) * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i) ≤ (∑ i ∈ s, x i) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert i s hi ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [sum_products_insert x hi k, sum_insert hi]
      apply le_trans _ (binomial_two_terms (x i) _ (hx i) (sum_nonneg fun j _ ↦ hx j) k)
      have h := mul_le_mul_of_nonneg_left (ih k)
        (show 0 ≤ ((k : ℝ) + 1) * x i from mul_nonneg (by positivity) (hx i))
      have h' := ih (k + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one] at h' ⊢
      linarith only [h, h']

private theorem sum_le_products_inv {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    ∑ i, x i ≤ (∑ t ∈ univ.powersetCard (n - 1), ∏ i ∈ t, (x i)⁻¹) * ∏ i, x i := by
  let f := fun i : Fin n ↦ univ.erase i
  have hf : Function.Injective f := by
    intro i j hij
    by_contra h
    have hi : i ∈ f j := mem_erase.mpr ⟨h, mem_univ _⟩
    rw [← hij] at hi
    exact notMem_erase i _ hi
  have hs : univ.image f ⊆ univ.powersetCard (n - 1) := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _, by simp [f]⟩
  rw [sum_mul]
  calc
    ∑ i, x i = ∑ t ∈ univ.image f, (∏ i ∈ t, (x i)⁻¹) * ∏ i, x i := by
      rw [sum_image hf.injOn]
      refine sum_congr rfl fun i hi ↦ ?_
      have hprod : 0 < ∏ j ∈ f i, x j := prod_pos fun j _ ↦ hx j
      rw [prod_inv_distrib, ← mul_prod_erase univ x hi, mul_left_comm,
        inv_mul_cancel₀ hprod.ne', mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦
      mul_nonneg (prod_nonneg fun i _ ↦ inv_nonneg.mpr (hx i).le)
        (prod_nonneg fun i _ ↦ (hx i).le)

/-- Taking three unit eigenvalues refutes the first-power scalar display on p. 41. -/
theorem trace_scalar_printed_counterexample :
    let x : Fin 3 → ℝ := fun _ ↦ 1
    (∀ i, 0 < x i) ∧ ¬ (∑ i, x i) ≤ 1 / ((3 - 1 : ℕ).factorial : ℝ) *
      (∑ i, 1 / x i) * (∏ j, x j) := by
  norm_num [Nat.factorial]

/-- The scalar reduction with exponent `n - 1` and the printed factorial. -/
theorem trace_scalar_corrected (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    ∑ i, x i ≤ 1 / ((n - 1).factorial : ℝ) *
      (∑ i, 1 / x i) ^ (n - 1) * ∏ j, x j := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    refine (sum_le_products_inv x hx).trans (mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun i _ ↦ (hx i).le))
    simp only [one_div, Nat.add_sub_cancel]
    rw [le_inv_mul_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
    exact factorial_mul_products_le (fun i ↦ (x i)⁻¹) (fun i ↦ inv_nonneg.mpr (hx i).le) univ n

private theorem trace_inv_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    A⁻¹.trace = (↑(∑ i, 1 / hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
  let U := conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
  let d : Fin n → ℂ := fun i ↦ ↑(1 / hA.isHermitian.eigenvalues i : ℝ)
  have hid : A⁻¹ = U (diagonal d) := by
    apply Matrix.inv_eq_left_inv
    conv_lhs => rhs; rw [hA.isHermitian.spectral_theorem]
    unfold U
    rw [← map_mul, diagonal_mul_diagonal]
    have h : (fun i ↦ d i * (RCLike.ofReal ∘ hA.isHermitian.eigenvalues : Fin n → ℂ) i) = (fun _ ↦ 1) := by
      ext i
      simp [d, (hA.eigenvalues_pos i).ne']
    rw [h, diagonal_one, map_one]
  rw [hid]
  unfold U
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, Matrix.one_mul,
    trace_diagonal, Complex.ofReal_sum]

/-- Reference matrix equal to the identity. The trace of the inverse is
computed from the same diagonalization as the trace and determinant. -/
theorem positive_trace_det {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) :
    A.trace ≤ A⁻¹.trace ^ (n - 1) / ((n - 1).factorial : ℂ) * A.det := by
  have h := (RCLike.ofReal_le_ofReal (K := ℂ)).mpr
    (trace_scalar_corrected n hn _ hA.eigenvalues_pos)
  rw [trace_inv_eq_sum hA, hA.isHermitian.trace_eq_sum_eigenvalues,
    hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_sum, ← RCLike.ofReal_prod]
  rw [one_div, inv_mul_eq_div] at h
  simp only [RCLike.ofReal_mul, RCLike.ofReal_div, RCLike.ofReal_pow,
    RCLike.ofReal_natCast] at h
  exact h

open scoped MatrixOrder in
/-- The first display of KAWA p. 41 for any two positive definite Hermitian
matrices. A change of basis reduces the reference metric A to the identity. -/
theorem relative_trace_det (n : ℕ) (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) :
    (A⁻¹ * B).trace ≤
      (B⁻¹ * A).trace ^ (n - 1) / ((n - 1).factorial : ℂ) * (B.det / A.det) := by
  obtain ⟨R, hR, h⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hA.inv.isStrictlyPositive
  have hC : (star R * B * R).PosDef := hR.posDef_star_left_conjugate_iff.mpr hB
  have ht : (star R * B * R).trace = (A⁻¹ * B).trace := by
    rw [trace_mul_cycle, h]
  have hu : (star R * B * R)⁻¹.trace = (B⁻¹ * A).trace := by
    let := hA.isUnit.invertible
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, trace_mul_cycle', trace_mul_cycle',
      ← Matrix.mul_inv_rev R (star R), ← h, Matrix.inv_inv_of_invertible]
  have hd : (star R * B * R).det = B.det / A.det := by
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_mul] at hdet
    rw [det_mul, det_mul, div_eq_mul_inv, hdet]
    ring
  simpa only [ht, hu, hd] using positive_trace_det hn _ hC

end KAWA
