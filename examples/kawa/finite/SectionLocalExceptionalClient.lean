module

import SectionLocalExceptional
import Mathlib.Util.AssertNoSorry

/-! # Area collapse on a section and its consequence for the singularity set -/

noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped Topology ENNReal
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry section_subset_singularitySet_of_period_zero
#print axioms section_subset_singularitySet_of_period_zero
assert_no_sorry exceptional_period_zero
#print axioms exceptional_period_zero
assert_no_sorry exceptional_subset_singularitySet
#print axioms exceptional_subset_singularitySet

variable {q : ↥(closedForms 2 Surface)} {v : ℝ → ↥(closedForms 2 Surface)}

example (h : IsKahler q) (τ : ℝ) (hτ : 0 < τ) (hv : IsKahlerRicciFlow q v τ)
    (i : Bool) (hc : Tendsto (fun s ↦ period i (v s)) (𝓝[<] τ) (𝓝 0)) :
    Set.range (sectionMap i) ⊆ singularitySet v τ :=
  section_subset_singularitySet_of_period_zero h hτ hv i hc

example (h : IsKahler q) (hq : classOf 2 Surface q = (4 : ℝ) • a - b)
    (hv : IsForwardMaximal q v (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    Tendsto (fun s ↦ topPowerIntegral Sphere.fubiniStudy_kahler (restrictForm false (v s)))
      (𝓝[<] (1 / (2 * Real.pi))) (𝓝 0) :=
  exceptional_period_zero h hq hv

example (h : IsKahler q) (hq : classOf 2 Surface q = (4 : ℝ) • a - b)
    (hv : IsForwardMaximal q v (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    Set.range exceptional ⊆ singularitySet v (1 / (2 * Real.pi)) :=
  exceptional_subset_singularitySet h hq hv

end KAWA.Ruled
