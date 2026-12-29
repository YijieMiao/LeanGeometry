module

public import LeanGeometry.Analysis.Matrix.JacobiDet
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Real logarithm of the real part of the complex determinant -/

public section
namespace KAWA.Elliptic
open scoped ComplexOrder Matrix.Norms.Elementwise ContDiff

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- At a positive definite matrix, Jacobi's formula gives the real
trace in every complex matrix direction along a real parameter. -/
theorem real_log_variation {A : Mat} (hA : A.PosDef) (B : Mat) :
    HasDerivAt (fun t : ℝ ↦ Real.log (A + t • B).det.re) (A⁻¹ * B).trace.re 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ A + t • B) B 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
  have hi : IsUnit (A + (0 : ℝ) • B).det := by
    rw [zero_smul, add_zero]
    exact isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hdet := (hasDerivWithinAt_det (hd.hasDerivWithinAt (s := Set.univ)) hi).hasDerivAt
    Filter.univ_mem
  rw [zero_smul, add_zero] at hdet
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdet
  change HasDerivAt (fun t : ℝ ↦ (A + t • B).det.re) (A.det * (A⁻¹ * B).trace).re 0 at hr
  have hp := Complex.pos_iff.mp hA.det_pos
  rw [Complex.mul_re, ← hp.2, zero_mul, sub_zero] at hr
  have ht := hr.log (show (A + (0 : ℝ) • B).det.re ≠ 0 by
    rw [zero_smul, add_zero]
    exact hp.1.ne')
  rw [zero_smul, add_zero, mul_div_cancel_left₀ _ hp.1.ne'] at ht
  exact ht

/-- Smoothness on the full real open set where the determinant has
nonzero real part. -/
theorem smooth_log_matrix {A : Mat} (hA : A.det.re ≠ 0) :
    ContDiffAt ℝ ∞ (fun X : Mat ↦ Real.log X.det.re) A := by
  have hd : ContDiffAt ℝ ∞ (fun X : Mat ↦ X.det) A := by
    have he : ContDiffAt ℝ ∞ (fun X : Mat ↦ (X : Fin n → Fin n → ℂ)) A := contDiffAt_id
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
      contDiffAt_pi.mp (contDiffAt_pi.mp he (σ i)) i)
  exact (Complex.reCLM.contDiff.contDiffAt.comp A hd).log hA

end KAWA.Elliptic
