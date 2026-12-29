module

import MixedExpansion
import Mathlib.Util.AssertNoSorry

/-! # Complex coordinate expansion from the public import -/

noncomputable section
namespace KAWA.RealChart.ExpansionTests

open scoped ComplexConjugate

assert_no_sorry KAWA.RealChart.twist
#print axioms KAWA.RealChart.twist
assert_no_sorry KAWA.RealChart.mixedComponent_update_smul
#print axioms KAWA.RealChart.mixedComponent_update_smul
assert_no_sorry KAWA.RealChart.mixedComponent_smul
#print axioms KAWA.RealChart.mixedComponent_smul
assert_no_sorry KAWA.RealChart.mixedComponent_expansion
#print axioms KAWA.RealChart.mixedComponent_expansion

variable {k r : ℕ}
local notation "W" => (Fin k → ℂ)
variable (q : Fin r → Bool) (S : (Fin k → ℂ) [×r]→L[ℝ] ℝ)
  (u : Fin r → Fin k → ℂ)

example (z : ℂ) : twist true z = z := rfl
example (z : ℂ) : twist false z = conj z := rfl

example (i : Fin r) (α : ℂ) (x : W) :
    mixedComponent (chartJ k) q S (Function.update u i (α • x)) =
      (if q i then α else conj α) * mixedComponent (chartJ k) q S (Function.update u i x) :=
  mixedComponent_update_smul q S u i α x

example (c : Fin r → ℂ) :
    mixedComponent (chartJ k) q S (fun i ↦ c i • u i) =
      (∏ i, if q i then c i else conj (c i)) * mixedComponent (chartJ k) q S u :=
  mixedComponent_smul q S u c

example :
    mixedComponent (chartJ k) q S u =
      ∑ a : Fin r → Fin k, (∏ i, if q i then u i (a i) else conj (u i (a i))) *
        mixedComponent (chartJ k) q S (fun i ↦ Pi.single (a i) 1) :=
  mixedComponent_expansion q S u

example (T : W [×2]→L[ℝ] ℝ) (x y : W) :
    mixedComponent (chartJ k) ![true,false] T ![x,y] =
      ∑ a : Fin 2 → Fin k, (x (a 0) * conj (y (a 1))) *
        mixedComponent (chartJ k) ![true,false] T (fun i ↦ Pi.single (a i) 1) := by
  rw [mixedComponent_expansion]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.prod_univ_two]
  rfl

end KAWA.RealChart.ExpansionTests
