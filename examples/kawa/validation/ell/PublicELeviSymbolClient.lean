module

import KAWAElliptic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Util.AssertNoSorry

/-! # Testing the real principal coefficients of the log determinant -/

namespace KAWA.Elliptic
open scoped ComplexOrder Matrix.Norms.Elementwise ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => (Fin n → ℂ)
local notation "H" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

noncomputable example (L : E ≃L[ℝ] V) : H →L[ℝ] Mat := realLevi L

example (L : E ≃L[ℝ] V) (w : V → ℝ) (z : E) :
    realLevi L (fderiv ℝ (fderiv ℝ (w ∘ L)) z) =
      leviMatrix (fderiv ℝ (fderiv ℝ w) (L z)) :=
  realLevi_comp L w z

example (L : E ≃L[ℝ] V) (A : Mat) (B : H) :
    (A⁻¹ * realLevi L B).trace.re =
      ∑ i, ∑ j, complexHeatMatrix L A i j *
        B (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j) :=
  realLevi_trace L A B

-- Vary the Hessian component of the equation, keeping the background
-- matrix fixed. Only the matrix at the evaluation point is positive.
example (L : E ≃L[ℝ] V) (A : Mat) (M : H) (hp : (A + realLevi L M).PosDef) (B : H) :
    ContDiffAt ℝ ∞ (fun Y : H ↦ Real.log (A + realLevi L Y).det.re) M ∧
      fderiv ℝ (fun Y : H ↦ Real.log (A + realLevi L Y).det.re) M B =
        ∑ i, ∑ j, complexHeatMatrix L (A + realLevi L M) i j *
          B (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  let F := fun X : Mat ↦ Real.log X.det.re
  let G := fun Y : H ↦ A + realLevi L Y
  have hF : ContDiffAt ℝ ∞ F (G M) := smooth_log_matrix (Complex.pos_iff.mp hp.det_pos).1.ne'
  have hG : ContDiffAt ℝ ∞ G M := contDiffAt_const.add (realLevi L).contDiff.contDiffAt
  refine ⟨hF.comp M hG, ?_⟩
  have hD := (hF.differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ G M + t • realLevi L B) (realLevi L B) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (realLevi L B)).const_add (G M)
  have ht := hD.comp_hasDerivAt_of_eq 0 hd (by rw [zero_smul, add_zero])
  have hg : HasFDerivAt G (realLevi L) M := (realLevi L).hasFDerivAt.const_add A
  change fderiv ℝ (F ∘ G) M B = _
  rw [(hD.comp M hg).fderiv]
  exact (ht.unique (real_log_variation hp (realLevi L B))).trans (realLevi_trace L _ B)

assert_no_sorry KAWA.Elliptic.realLevi
assert_no_sorry KAWA.Elliptic.realLevi_comp
assert_no_sorry KAWA.Elliptic.realLevi_trace
#print axioms KAWA.Elliptic.realLevi
#print axioms KAWA.Elliptic.realLevi_comp
#print axioms KAWA.Elliptic.realLevi_trace

end KAWA.Elliptic
