module

public import LeanWorkspace.KAWA.VerticalBlock
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! # The mixed block in the pointwise calculation on KAWA p. 71

The example allows every positive scale, in particular `ρ = exp (-t/2)`.
It concerns algebraic data at a point in fixed product coordinates. It
does not construct a Kähler–Ricci flow or address the theorem's conclusion.
-/

public section

namespace KAWA

open Matrix
open scoped ComplexOrder

section

variable {d : ℕ} (R : Matrix (Fin d) (Fin d) ℂ)

private theorem family_comparable :
    let G := fromBlocks (1 + 1) R Rᴴ (Rᴴ * R)
    let H := fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (Rᴴ * R)
    ((3 : ℕ) • H - G).PosSemidef ∧ ((3 : ℕ) • G - H).PosSemidef := by
  let U := fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) (-R) 0 R
  let V := fromBlocks (1 + 1) R (1 : Matrix (Fin d) (Fin d) ℂ) R
  dsimp only
  constructor
  · convert posSemidef_conjTranspose_mul_self U using 1
    simp only [U, sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg, fromBlocks_add,
      fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj, conjTranspose_one,
      conjTranspose_zero, conjTranspose_neg]
    exact ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring, by noncomm_ring⟩
  · convert posSemidef_conjTranspose_mul_self V using 1
    simp only [V, sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg, fromBlocks_add,
      fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj, conjTranspose_one,
      conjTranspose_add]
    exact ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring, by abel⟩

private theorem family_positive (hR : IsUnit R) :
    (fromBlocks (1 + 1) R Rᴴ (Rᴴ * R)).PosDef := by
  let U := fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 1 R
  have hU : IsUnit U := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, hR⟩
  have hpos := hU.posDef_star_left_conjugate_iff.mpr (Matrix.PosDef.one (R := ℂ))
  simpa only [U, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, Matrix.mul_one, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul,
    Matrix.mul_zero, zero_add, add_zero] using hpos

private theorem family_schur (hR : IsUnit R) :
    1 + 1 - R * (Rᴴ * R)⁻¹ * Rᴴ = 1 := by
  let := hR.invertible
  have hD : (Rᴴ * R).PosDef := (family_positive R hR).submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  have h : R * (Rᴴ * R)⁻¹ * Rᴴ = 1 := by
    apply Matrix.mul_left_injective_of_invertible R
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one,
      Matrix.one_mul]
  rw [h, add_sub_cancel_right]

private theorem family_volume (hR : IsUnit R) :
    (fromBlocks (1 + 1) R Rᴴ (Rᴴ * R)).det = (Rᴴ * R).det := by
  have hD : (Rᴴ * R).PosDef := (family_positive R hR).submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, family_schur R hR, det_one, mul_one]

private theorem family_horizontal (hR : IsUnit R) :
    let G := fromBlocks (1 + 1) R Rᴴ (Rᴴ * R)
    let P := fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) (0 : Matrix (Fin d) (Fin d) ℂ)
      (0 : Matrix (Fin d) (Fin d) ℂ) 0
    (G⁻¹ * P).trace = d := by
  have hG := family_positive R hR
  have hD : (Rᴴ * R).PosDef := hG.submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  let := hG.isUnit.invertible
  let := invertibleOfFromBlocks₂₂Invertible (1 + 1) R Rᴴ (Rᴴ * R)
  have h := invOf_fromBlocks₂₂_eq (1 + 1) R Rᴴ (Rᴴ * R)
  simp only [invOf_eq_nonsing_inv, family_schur R hR, inv_one] at h
  dsimp only
  rw [h, fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

private theorem family_vertical (hR : IsUnit R) :
    let G := fromBlocks (1 + 1) R Rᴴ (Rᴴ * R)
    let V := fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) 0 0 (Rᴴ * R)
    (G⁻¹ * V).trace = (d : ℂ) + d := by
  have hG := family_positive R hR
  have hD : (Rᴴ * R).PosDef := hG.submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  dsimp only
  rw [vertical_trace_add hG, family_schur R hR, inv_one, Matrix.mul_one,
    Matrix.inv_mul_of_invertible, Matrix.inv_mul_cancel_right_of_invertible,
    Matrix.mul_assoc, Matrix.inv_mul_of_invertible, trace_one, Fintype.card_fin]

/-- An invertible mixed block gives a family of uniformly comparable matrices
of equal determinant. Both horizontal and intrinsic vertical traces equal the
block dimension, whereas the ambient vertical trace is twice this number. -/
theorem mixed_block_family (hR : IsUnit R) :
    let I : Matrix (Fin d) (Fin d) ℂ := 1
    let D := Rᴴ * R
    let G := fromBlocks (I + I) R Rᴴ D
    let H := fromBlocks I 0 0 D
    let P := fromBlocks I (0 : Matrix (Fin d) (Fin d) ℂ) 0 (0 : Matrix (Fin d) (Fin d) ℂ)
    let V := fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) 0 0 D
    G.PosDef ∧ D.PosDef ∧ G.det = D.det ∧
      ((3 : ℕ) • H - G).PosSemidef ∧ ((3 : ℕ) • G - H).PosSemidef ∧
      (G⁻¹ * P).trace = d ∧ (D⁻¹ * D).trace = d ∧ (G⁻¹ * V).trace = (d : ℂ) + d := by
  have hG := family_positive R hR
  have hD : (Rᴴ * R).PosDef := hG.submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  exact ⟨hG, hD, family_volume R hR, (family_comparable R).1, (family_comparable R).2,
    family_horizontal R hR, by rw [Matrix.inv_mul_of_invertible, trace_one, Fintype.card_fin],
    family_vertical R hR⟩

end

/-- At every scale `ρ > 0`, take the real symmetric matrix `[[2, ρ], [ρ, ρ²]]`
as a Hermitian matrix. Its vertical trace discrepancy is one, independently
of the scale. Here the vertical metric and determinant are exactly `ρ²`. -/
theorem scaled_vertical_trace_counterexample (ρ : ℝ) (hρ : 0 < ρ) :
    let I : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R := (ρ : ℂ) • I
    let D := (ρ : ℂ) ^ 2 • I
    let G := fromBlocks (I + I) R R D
    let H := fromBlocks I 0 0 D
    let P := fromBlocks I (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let V := fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 D
    G.PosDef ∧ D.PosDef ∧ G.det = (ρ : ℂ) ^ 2 ∧
      ((3 : ℕ) • H - G).PosSemidef ∧ ((3 : ℕ) • G - H).PosSemidef ∧
      (G⁻¹ * P).trace = 1 ∧ (D⁻¹ * D).trace = 1 ∧ (G⁻¹ * V).trace = 2 ∧
      (G⁻¹ * V).trace ≠ (D⁻¹ * D).trace := by
  let I : Matrix (Fin 1) (Fin 1) ℂ := 1
  let R := (ρ : ℂ) • I
  have hR : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [R, I, det_smul] using hρ.ne'
  have hr : Rᴴ = R := by simp [R, I]
  have hd : R * R = (ρ : ℂ) ^ 2 • I := by
    rw [show R = (ρ : ℂ) • I by rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    simp [I]
  have hx := mixed_block_family R hR
  rw [hr, hd] at hx
  obtain ⟨hG, hD, hdet, hcomp, hcomp', hp, hi, hv⟩ := hx
  have hdetD : ((ρ : ℂ) ^ 2 • I).det = (ρ : ℂ) ^ 2 := by simp [I]
  rw [hdetD] at hdet
  rw [Nat.cast_one] at hp hi hv
  rw [show (1 : ℂ) + 1 = 2 by norm_num] at hv
  exact ⟨hG, hD, hdet, hcomp, hcomp', hp, hi, hv, by rw [hi, hv]; norm_num⟩

end KAWA
