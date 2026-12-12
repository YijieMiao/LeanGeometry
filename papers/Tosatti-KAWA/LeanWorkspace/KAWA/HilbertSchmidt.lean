module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Positivity
import LeanWorkspace.KAWA.SpectralEstimate

/-!
# Hilbert–Schmidt control from trace and determinant

Tosatti, KAWA, Lemma 5.18. We use the Frobenius norm throughout. The trace
and determinant bounds use the real-axis order on complex numbers.
-/

public section

namespace KAWA

open Matrix Unitary
open scoped ComplexOrder Matrix.Norms.Frobenius

private theorem frobenius_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ((‖B‖ ^ 2 : ℝ) : ℂ) = (B * Bᴴ).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- The identity on p. 63 relating the squared norm to the deviations of the eigenvalues. -/
theorem frobenius_sub_one_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) :
    ‖A - 1‖ ^ 2 = ∑ i, (hA.eigenvalues i - 1) ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobenius_sq, (hA.sub isHermitian_one).eq]
  let U := conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let d : Fin n → ℂ := fun i => ↑(hA.eigenvalues i) - 1
  have h : A - 1 = U (diagonal d) := by
    have hdiag : diagonal d =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℂ) - 1 := by
      rw [← diagonal_one, diagonal_sub]
      rfl
    rw [hdiag, map_sub, map_one]
    exact congrArg (· - 1) hA.spectral_theorem
  rw [h, ← map_mul, diagonal_mul_diagonal]
  unfold U
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal,
    Complex.ofReal_sum]
  simp only [d, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, sq]

/-- Explicit dimension-only bound, before existential introduction in Lemma 5.18. -/
theorem frobenius_sub_one_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (ht : A.trace ≤ (↑((n : ℝ) + ε) : ℂ)) (hd : (↑((1 : ℝ) - ε) : ℂ) ≤ A.det) :
    ‖A - 1‖ ^ 2 ≤ (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 1) * ε := by
  rw [frobenius_sub_one_sq_eq A hA.isHermitian]
  apply sum_sq_sub_one_le _ ε hA.eigenvalues_pos hε hε'
  · rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum] at ht
    exact (RCLike.ofReal_le_ofReal (K := ℂ)).mp ht
  · rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod] at hd
    exact (RCLike.ofReal_le_ofReal (K := ℂ)).mp hd

end KAWA
