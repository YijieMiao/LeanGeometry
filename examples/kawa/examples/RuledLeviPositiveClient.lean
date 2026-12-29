module

import RuledLeviPositive
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

noncomputable section
namespace KAWA.Ruled

open scoped ComplexOrder
local notation "V" => (Fin 2 → ℂ)

assert_no_sorry KAWA.Ruled.posDef_two_of_det
#print axioms KAWA.Ruled.posDef_two_of_det
assert_no_sorry KAWA.Ruled.ambientM_true_posDef
#print axioms KAWA.Ruled.ambientM_true_posDef
assert_no_sorry KAWA.Ruled.weighted_det
#print axioms KAWA.Ruled.weighted_det
assert_no_sorry KAWA.Ruled.weighted_posDef
#print axioms KAWA.Ruled.weighted_posDef

example {A : Matrix (Fin 2) (Fin 2) ℂ} (hh : A.IsHermitian)
    (h₁ : 0 < A 1 1) (hd : 0 < A.det) : A.PosDef :=
  posDef_two_of_det hh h₁ hd

example (z : V) : (ambientM true z).PosDef := ambientM_true_posDef z

example (r s : ℝ) (j : Bool) (z : V) :
    (r • ambientM j z + s • baseM z).det =
      ((r ^ 2 * ((if j then 1 else ‖z 1‖ ^ 2) / ambientD j z ^ 3) +
        r * s / (baseD z * ambientD j z ^ 2) : ℝ) : ℂ) :=
  weighted_det r s j z

example (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (j : Bool) (z : V) :
    (r • ambientM j z + s • baseM z).PosDef :=
  weighted_posDef hr hs j z

example {x y : ℝ} (hx : 0 < -y ∧ -y < x) (z : V) :
    ((x + y) • ambientM false z + (-y) • baseM z).PosDef :=
  weighted_posDef (by linarith [hx.2]) hx.1 false z

end KAWA.Ruled
