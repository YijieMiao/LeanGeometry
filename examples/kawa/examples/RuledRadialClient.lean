module

import RuledRadial
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open KAWA.Ruled MeasureTheory
local notation "E" => EuclideanSpace ℂ (Fin 2)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

assert_no_sorry KAWA.Ruled.radial_integral

example (r s : ℝ) :
    (∫ z : E, r ^ 2 * (1 / ambientD true z.ofLp ^ 3) +
      r * s / (baseD z.ofLp * ambientD true z.ofLp ^ 2)) =
      Real.pi ^ 2 / 2 * (r ^ 2 + 2 * r * s) :=
  radial_integral r s

example (x y : ℝ) :
    8 * (∫ z : E, ((x+y) / (2*Real.pi)) ^ 2 * (1 / ambientD true z.ofLp ^ 3) +
      ((x+y) / (2*Real.pi)) * (-y / (2*Real.pi)) /
        (baseD z.ofLp * ambientD true z.ofLp ^ 2)) = x ^ 2 - y ^ 2 := by
  rw [radial_integral]
  field_simp
  ring
