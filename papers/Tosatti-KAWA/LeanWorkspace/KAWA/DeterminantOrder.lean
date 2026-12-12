module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Comparison of determinants of positive Hermitian matrices

The determinant step in the maximum argument on p. 13 of the KAWA notes.
-/

public section

namespace KAWA

open Matrix Unitary
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- Adding a positive semidefinite matrix to the identity multiplies its
determinant by the product of `1 + λ` over nonnegative eigenvalues. -/
theorem one_le_det_one_add (hA : A.PosSemidef) : 1 ≤ (1 + A).det := by
  let U := conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := RCLike.ofReal ∘ hA.isHermitian.eigenvalues
  have hd : 1 + A = U (1 + diagonal d) := by
    rw [map_add, map_one]
    exact congrArg (1 + ·) hA.isHermitian.spectral_theorem
  rw [hd]
  unfold U
  rw [conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self,
    Matrix.one_mul, ← diagonal_one, diagonal_add, det_diagonal]
  apply Finset.one_le_prod₀
  intro i _
  exact le_add_of_nonneg_right (RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg i))

/-- Determinant monotonicity in the Loewner order, proved by factoring the
positive increment and applying the matrix determinant lemma. -/
theorem det_le_det_of_posDef (hA : A.PosDef) (hAB : A ≤ B) : A.det ≤ B.det := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hAB)
  have he : B = A + Rᴴ * R := by rw [← star_eq_conjTranspose, ← hR, add_sub_cancel]
  rw [he, Matrix.det_add_mul _ _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]
  exact le_mul_of_one_le_right hA.det_pos.le
    (one_le_det_one_add (hA.posSemidef.inv.mul_mul_conjTranspose_same R))

/-- Monotonicity after taking real determinants and the logarithm. -/
theorem log_det_le_log_det (hA : A.PosDef) (hAB : A ≤ B) :
    Real.log A.det.re ≤ Real.log B.det.re :=
  Real.log_le_log (Complex.pos_iff.mp hA.det_pos).1
    (Complex.le_def.mp (det_le_det_of_posDef hA hAB)).1

end KAWA
