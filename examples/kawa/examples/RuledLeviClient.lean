module

import RuledLevi
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Ruled

open Complex
open scoped ComplexConjugate ContDiff ComplexOrder
local notation "V" => (Fin 2 → ℂ)

assert_no_sorry KAWA.Ruled.baseD
#print axioms KAWA.Ruled.baseD
assert_no_sorry KAWA.Ruled.ambientD
#print axioms KAWA.Ruled.ambientD
assert_no_sorry KAWA.Ruled.baseD_pos
#print axioms KAWA.Ruled.baseD_pos
assert_no_sorry KAWA.Ruled.ambientD_pos
#print axioms KAWA.Ruled.ambientD_pos
assert_no_sorry KAWA.Ruled.baseD_smooth
#print axioms KAWA.Ruled.baseD_smooth
assert_no_sorry KAWA.Ruled.ambientD_smooth
#print axioms KAWA.Ruled.ambientD_smooth
assert_no_sorry KAWA.Ruled.log_baseD_smooth
#print axioms KAWA.Ruled.log_baseD_smooth
assert_no_sorry KAWA.Ruled.log_ambientD_smooth
#print axioms KAWA.Ruled.log_ambientD_smooth
assert_no_sorry KAWA.Ruled.baseM
#print axioms KAWA.Ruled.baseM
assert_no_sorry KAWA.Ruled.ambientM
#print axioms KAWA.Ruled.ambientM
assert_no_sorry KAWA.Ruled.baseM_eq
#print axioms KAWA.Ruled.baseM_eq
assert_no_sorry KAWA.Ruled.ambientM_00
#print axioms KAWA.Ruled.ambientM_00
assert_no_sorry KAWA.Ruled.ambientM_11
#print axioms KAWA.Ruled.ambientM_11
assert_no_sorry KAWA.Ruled.ambientM_01
#print axioms KAWA.Ruled.ambientM_01
assert_no_sorry KAWA.Ruled.ambientM_10
#print axioms KAWA.Ruled.ambientM_10
assert_no_sorry KAWA.Ruled.ambientM_exc
#print axioms KAWA.Ruled.ambientM_exc
assert_no_sorry KAWA.Ruled.ambientM_det
#print axioms KAWA.Ruled.ambientM_det

example (z : V) :
    ContDiffAt ℝ ∞ (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2)) z :=
  log_baseD_smooth z

example (z : V) :
    ContDiffAt ℝ ∞ (fun y : V ↦ Real.log (1 + (1 + ‖y 0‖ ^ 2) * ‖y 1‖ ^ 2)) z :=
  log_ambientD_smooth false z

example (z : V) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2))) z) =
      Matrix.single 0 0 ((((1 + ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ)) : ℂ) :=
  baseM_eq z

example (z : V) :
    (leviMatrix (fderiv ℝ (fderiv ℝ
      (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2))) z)).det =
        ((1 / (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 3 : ℝ) : ℂ) :=
  ambientM_det true z

example (z : V) :
    (leviMatrix (fderiv ℝ (fderiv ℝ
      (fun y : V ↦ Real.log (1 + (1 + ‖y 0‖ ^ 2) * ‖y 1‖ ^ 2))) z)).det =
        ((‖z 1‖ ^ 2 / (1 + (1 + ‖z 0‖ ^ 2) * ‖z 1‖ ^ 2) ^ 3 : ℝ) : ℂ) :=
  ambientM_det false z

example (j : Bool) (z : V) : 0 < ambientM j z 1 1 := by
  rw [ambientM_11, Complex.pos_iff,ofReal_re,ofReal_im]
  exact ⟨div_pos (baseD_pos z) (pow_pos (ambientD_pos j z) 2),rfl⟩

example (z : V) (hz : z 1 = 0) :
    ambientM false z 0 0 = 0 ∧ ambientM false z 0 1 = 0 ∧
      ambientM false z 1 0 = 0 ∧ ambientM false z 1 1 = (baseD z : ℂ) := by
  simp [ambientM_exc z hz,ambientM_01,ambientM_10,ambientM_11,hz,ambientD]

end KAWA.Ruled
