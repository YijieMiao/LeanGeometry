module

import SectionLocalAnalytic
import Mathlib.Util.AssertNoSorry

/-! # Geometry of the singularity set for the flow of Example 4.2 -/

noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped Topology ENNReal
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "V" => (Fin 2 → ℂ)

assert_no_sorry exceptional_regular
#print axioms exceptional_regular
assert_no_sorry exceptional_analytic
#print axioms exceptional_analytic
assert_no_sorry exceptional_irreducible
#print axioms exceptional_irreducible
assert_no_sorry singularitySet_analytic_example_4_2
#print axioms singularitySet_analytic_example_4_2

example (x : Surface) (hx : x ∈ range exceptional) :
    ∃ e : Chart 2 Surface, x ∈ e.val.source ∧ e.val.target = univ ∧
      ∀ z ∈ e.val.source, z ∈ range exceptional ↔ e.val z 1 = 0 :=
  exceptional_regular hx

example : IsAnalyticSubvariety V (Set.range exceptional) := exceptional_analytic

example : IsIrreducibleAnalyticSubvariety V (Set.range exceptional) :=
  exceptional_irreducible

example {q : ↥(closedForms 2 Surface)} {v : ℝ → ↥(closedForms 2 Surface)}
    (h : IsKahler q) (hq : classOf 2 Surface q = (4 : ℝ) • a - b)
    (hv : IsForwardMaximal q v (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    let Z := singularitySet v (1 / (2 * Real.pi))
    Z = Set.range exceptional ∧
      IsAnalyticSubvariety V Z ∧ IsIrreducibleAnalyticSubvariety V Z ∧
        ∀ y ∈ Z, ∃ e : Chart 2 Surface, y ∈ e.val.source ∧ e.val.target = univ ∧
          ∀ z ∈ e.val.source, z ∈ Z ↔ e.val z 1 = 0 :=
  singularitySet_analytic_example_4_2 h hq hv

end KAWA.Ruled
