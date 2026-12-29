module

import CurveLevi
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

noncomputable section
namespace KAWA
open Complex
local notation "V" => (Fin 1 → ℂ)

assert_no_sorry KAWA.curve_levi
#print axioms KAWA.curve_levi
assert_no_sorry KAWA.flat_levi
#print axioms KAWA.flat_levi

example (a : ℝ) (z : V) (hz : 0 < 1 + a * ‖z 0‖ ^ 2) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ Real.log (1 + a * ‖w 0‖ ^ 2))) z) 0 0 =
      ((a * (1 + a * ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) :=
  curve_levi a z hz

example (z : V) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ Real.log (1 + ‖w 0‖ ^ 2))) z) 0 0 =
      (((1 + ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
  simpa only [one_mul] using curve_levi 1 z (by positivity)

example (z : V) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ ‖w 0‖ ^ 2)) z) 0 0 = 1 :=
  flat_levi z

example (z : V) (h : ‖z 0‖ < 1) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun w : V ↦ -Real.log (1 - ‖w 0‖ ^ 2))) z) 0 0 =
      (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
  let f := fun w : V ↦ Real.log (1 - ‖w 0‖ ^ 2)
  have hf : leviMatrix (fderiv ℝ (fderiv ℝ f) z) 0 0 =
      -(((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg, ofReal_neg] using
      curve_levi (-1) z (by nlinarith [norm_nonneg (z 0)])
  rw [← neg_neg (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ), ← hf]
  change leviMatrix (fderiv ℝ (fderiv ℝ (-f)) z) 0 0 = _
  rw [show fderiv ℝ (-f) = -fderiv ℝ f from funext fun _ ↦ fderiv_neg, fderiv_neg]
  apply Complex.ext <;> simp [leviMatrix, leviValue] <;> ring

end KAWA
