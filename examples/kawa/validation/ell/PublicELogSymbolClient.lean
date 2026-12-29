module

import KAWAElliptic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Util.AssertNoSorry

/-! # The logarithmic differential along a matrix field -/

namespace KAWA.Elliptic
open scoped ComplexOrder Matrix.Norms.Elementwise ContDiff

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example {A : Mat} (hA : A.PosDef) (B : Mat) :
    HasDerivAt (fun t : ℝ ↦ Real.log (A + t • B).det.re) (A⁻¹ * B).trace.re 0 :=
  real_log_variation hA B

example {A : Mat} (hA : A.det.re ≠ 0) :
    ContDiffAt ℝ ∞ (fun X : Mat ↦ Real.log X.det.re) A :=
  smooth_log_matrix hA

-- The direction supplied by a smooth matrix field can be completely
-- arbitrary. Positivity of the field is only required at the base point.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Mat} {x : E} (hG : ContDiffAt ℝ ∞ G x) (hp : (G x).PosDef) (v : E) :
    ContDiffAt ℝ ∞ (fun y ↦ Real.log (G y).det.re) x ∧
      fderiv ℝ (fun y ↦ Real.log (G y).det.re) x v = ((G x)⁻¹ * fderiv ℝ G x v).trace.re := by
  let F := fun X : Mat ↦ Real.log X.det.re
  let B := fderiv ℝ G x v
  have hF : ContDiffAt ℝ ∞ F (G x) := smooth_log_matrix (Complex.pos_iff.mp hp.det_pos).1.ne'
  refine ⟨hF.comp x hG, ?_⟩
  have hD := (hF.differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ G x + t • B) B 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add (G x)
  change fderiv ℝ (F ∘ G) x v = _
  rw [(hD.comp x (hG.differentiableAt (by simp)).hasFDerivAt).fderiv]
  have ht := hD.comp_hasDerivAt_of_eq 0 hd (by rw [zero_smul, add_zero])
  exact ht.unique (real_log_variation hp B)

assert_no_sorry KAWA.Elliptic.real_log_variation
assert_no_sorry KAWA.Elliptic.smooth_log_matrix
#print axioms KAWA.Elliptic.real_log_variation
#print axioms KAWA.Elliptic.smooth_log_matrix

end KAWA.Elliptic
