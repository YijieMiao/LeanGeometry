module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum

/-! # The vertical contraction in the proof of KAWA Theorem 5.17

In fixed product coordinates a vertical form is extended by zero on the
base. Its contraction with the ambient inverse uses a Schur complement.
The example tests only the displayed trace identity on p. 71.
-/

public section

namespace KAWA

open Matrix
open scoped ComplexOrder

section

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [RCLike 𝕜] {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix n m 𝕜} {D : Matrix n n 𝕜}

/-- The vertical block of the ambient inverse in arbitrary product coordinates. -/
theorem inverse_vertical_block (h : (fromBlocks A B C D).PosDef) :
    ((fromBlocks A B C D)⁻¹).toBlocks₂₂ = (D - C * A⁻¹ * B)⁻¹ := by
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  let := hA.isUnit.invertible
  let := h.isUnit.invertible
  let := invertibleOfFromBlocks₁₁Invertible A B C D
  have heq := congrArg Matrix.toBlocks₂₂ (invOf_fromBlocks₁₁_eq A B C D)
  simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₂₂] using heq

/-- The discrepancy from inverting the vertical restriction is a mixed-block term. -/
theorem inverse_vertical_block_add (h : (fromBlocks A B C D).PosDef) :
    ((fromBlocks A B C D)⁻¹).toBlocks₂₂ =
      D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹ := by
  have hD : D.PosDef := h.submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  let := h.isUnit.invertible
  let := invertibleOfFromBlocks₂₂Invertible A B C D
  have heq := congrArg Matrix.toBlocks₂₂ (invOf_fromBlocks₂₂_eq A B C D)
  simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₂₂] using heq

omit [DecidableEq m] [DecidableEq n] in
private theorem trace_mul_vertical (G : Matrix (m ⊕ n) (m ⊕ n) 𝕜) (E : Matrix n n 𝕜) :
    (G * fromBlocks 0 0 0 E).trace = (G.toBlocks₂₂ * E).trace := by
  conv_lhs => rw [← G.fromBlocks_toBlocks, fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, trace, Fintype.sum_sum_type, Matrix.diag_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero]

/-- Correct contraction of a vertical tensor extended by zero on horizontal coordinates. -/
theorem vertical_trace_schur (h : (fromBlocks A B C D).PosDef) (E : Matrix n n 𝕜) :
    ((fromBlocks A B C D)⁻¹ * fromBlocks 0 0 0 E).trace =
      ((D - C * A⁻¹ * B)⁻¹ * E).trace := by
  rw [trace_mul_vertical, inverse_vertical_block h]

/-- The discrepancy between ambient and intrinsic traces in product coordinates. -/
theorem vertical_trace_add (h : (fromBlocks A B C D).PosDef) (E : Matrix n n 𝕜) :
    ((fromBlocks A B C D)⁻¹ * fromBlocks 0 0 0 E).trace =
      (D⁻¹ * E).trace + (D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹ * E).trace := by
  rw [trace_mul_vertical, inverse_vertical_block_add h, Matrix.add_mul, trace_add]

open scoped MatrixOrder in
private theorem weighted_trace_nonneg_and_eq_zero
    {S : Matrix m m 𝕜} {E : Matrix n n 𝕜}
    (hS : S.PosDef) (hE : E.PosDef) (X : Matrix m n 𝕜) :
    0 ≤ (Xᴴ * S * X * E).trace ∧ ((Xᴴ * S * X * E).trace = 0 ↔ X = 0) := by
  obtain ⟨U, hu, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hS.isStrictlyPositive
  obtain ⟨V, hv, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hE.isStrictlyPositive
  have heq : (Xᴴ * (star U * U) * X * (V * star V)).trace =
      ((U * X * V)ᴴ * (U * X * V)).trace := by
    rw [trace_mul_cycle']
    simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
  rw [heq, trace_conjTranspose_mul_self_eq_zero_iff]
  refine ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, ?_⟩
  let := hu.invertible
  let := hv.invertible
  exact (Matrix.mul_left_injective_of_invertible V).eq_iff' (Matrix.zero_mul V) |>.trans
    ((Matrix.mul_right_injective_of_invertible U).eq_iff' (Matrix.mul_zero U))

/-- With a positive fiber metric, the ambient trace dominates the fiber trace.
Equality holds precisely when the mixed block vanishes in these coordinates. -/
theorem vertical_trace_comparison (h : (fromBlocks A B C D).PosDef)
    {E : Matrix n n 𝕜} (hE : E.PosDef) :
    (D⁻¹ * E).trace ≤ ((fromBlocks A B C D)⁻¹ * fromBlocks 0 0 0 E).trace ∧
    (((fromBlocks A B C D)⁻¹ * fromBlocks 0 0 0 E).trace = (D⁻¹ * E).trace ↔ B = 0) := by
  have hD : D.PosDef := h.submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  have hC := (isHermitian_fromBlocks_iff.mp h.isHermitian).2.1
  subst C
  have hS : (A - B * D⁻¹ * Bᴴ).PosDef := by
    apply ((PosDef.fromBlocks₂₂ A B hD).mp h.posSemidef).posDef_iff_isUnit.mpr
    simpa only [invOf_eq_nonsing_inv] using
      (isUnit_fromBlocks_iff_of_invertible₂₂.mp h.isUnit)
  obtain ⟨hle, heq⟩ := weighted_trace_nonneg_and_eq_zero hS.inv hE (B * D⁻¹)
  rw [vertical_trace_add h, le_add_iff_nonneg_right, add_eq_left]
  rw [Matrix.mul_inv_eq_iff_eq_mul_of_invertible, Matrix.zero_mul] at heq
  simpa only [conjTranspose_mul, hD.inv.isHermitian.eq, Matrix.mul_assoc]
    using And.intro hle heq

end

/-- At time zero, with both base and fiber complex one-dimensional, the positive
Hermitian matrix `[[2,1],[1,1]]` gives ambient trace two and fiber trace one.
This refutes the intermediate equality in fixed product coordinates, not the
asymptotic conclusion of Theorem 5.17. -/
theorem vertical_trace_counterexample :
    let I : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G := fromBlocks (I + I) I I I
    let V := fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 I
    G.PosDef ∧ I.PosDef ∧ (G⁻¹ * V).trace = 2 ∧
      (G.toBlocks₂₂⁻¹ * I).trace = 1 ∧
      (G⁻¹ * V).trace ≠ (G.toBlocks₂₂⁻¹ * I).trace := by
  let I : Matrix (Fin 1) (Fin 1) ℂ := 1
  let U := fromBlocks I 0 I I
  let G := fromBlocks (I + I) I I I
  let V := fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 I
  have hG : G.PosDef := by
    let : Invertible I := invertibleOne
    let : Invertible U := fromBlocksZero₁₂Invertible I I I
    have hU : IsUnit U := isUnit_of_invertible U
    have hpos := hU.posDef_star_left_conjugate_iff.mpr (Matrix.PosDef.one (R := ℂ))
    simpa only [U, I, G, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
      conjTranspose_one, Matrix.mul_one, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul,
      zero_add, add_zero] using hpos
  have left : (G⁻¹ * V).trace = 2 := by
    rw [vertical_trace_add hG]
    norm_num [I, sub_eq_add_neg]
  have right : (G.toBlocks₂₂⁻¹ * I).trace = 1 := by
    simp [G, I]
  exact ⟨hG, Matrix.PosDef.one, left, right, by rw [left, right]; norm_num⟩

end KAWA
