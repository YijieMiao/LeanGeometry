module

public import LeanWorkspace.KAWA.VolumeWedge
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Expansion of a mixed top power along a real line

For fixed row and column permutations, choose the slots contributed by A
in the ordinary product expansion. The two signs are independent of that
choice. Each subset can therefore be summed over the permutations first.
-/

public section
namespace KAWA
open Equiv Matrix
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem product_add_smul_transpose (A G : Mat) (t : ℝ) (σ τ : Perm (Fin n)) :
    (∏ i, (G + t • A)ᵀ (σ i) (τ i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (t : ℂ) ^ S.card * ∏ i, (if i ∈ S then Aᵀ else Gᵀ) (σ i) (τ i) := by
  rw [add_comm G]
  change (∏ i, ((t : ℂ) * A (τ i) (σ i) + G (τ i) (σ i))) = _
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
  apply congrArg ((t : ℂ) ^ S.card * ·)
  rw [← Finset.prod_mul_prod_compl S, Finset.compl_eq_univ_sdiff]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
    (Finset.prod_congr rfl fun i hi ↦ ?_)
  · rw [ite_eq_left hi, transpose_apply]
  · rw [ite_eq_right (Finset.mem_sdiff.mp hi).2, transpose_apply]

/-- Expansion of (G + t A)ⁿ with no invertibility or positivity hypothesis. -/
theorem topWedgeCoeff_add_smul (A G : Mat) (t : ℝ) :
    topWedgeCoeff (fun _ ↦ (G + t • A)ᵀ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (t : ℂ) ^ S.card * topWedgeCoeff (fun i ↦ if i ∈ S then Aᵀ else Gᵀ) := by
  simp only [topWedgeCoeff, product_add_smul_transpose, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ac_rfl

end KAWA
