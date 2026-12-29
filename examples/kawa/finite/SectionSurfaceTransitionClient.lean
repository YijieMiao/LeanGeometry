module

import SectionSurfaceTransition
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FinCases

/-! # The tangent direction has nonzero base component on the exceptional section -/

noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ, V)
variable {e : OpenPartialHomeomorph Surface V} {z : V}
set_option maxHeartbeats 1150000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (he : e ∈ maximalAtlas J ω Surface) (f : Chart 2 Surface)
    (hz : z ∈ e.target) (hx : e.symm z ∈ f.val.source) :
    Function.Injective (fderiv ℂ (f.val ∘ e.symm) z) ∧
      ContinuousAt (fderiv ℂ (f.val ∘ e.symm)) z ∧ ContDiffAt ℂ ω (f.val ∘ e.symm) z :=
  surface_transition he f hz hx

example (he : e ∈ maximalAtlas J ω Surface) (i : Bool) (hz : z ∈ e.target)
    (hx : e.symm z ∈ (chart i false).val.source) (hz₁ : z 1 = 0)
    (h : ∀ᶠ y in 𝓝 z, y 1 = 0 → e.symm y ∈ range exceptional) :
    (fderiv ℂ ((chart i false).val ∘ e.symm) z ![1,0]) 1 = 0 :=
  surface_transition_exceptional he i hz hx hz₁ h

example (he : e ∈ maximalAtlas J ω Surface) (i : Bool) (hz : z ∈ e.target)
    (hx : e.symm z ∈ (chart i false).val.source) (hz₁ : z 1 = 0)
    (h : ∀ y ∈ e.target, y 1 = 0 → e.symm y ∈ range exceptional) :
    (fderiv ℂ ((chart i false).val ∘ e.symm) z ![1,0]) 0 ≠ 0 := by
  let L := fderiv ℂ ((chart i false).val ∘ e.symm) z
  have hi := (surface_transition he (chart i false) hz hx).1
  have h₁ := surface_transition_exceptional he i hz hx hz₁
    ((e.open_target.eventually_mem hz).mono h)
  intro h₀
  have hz' : L ![1,0] = L 0 := by
    rw [map_zero]
    funext j
    fin_cases j
    · exact h₀
    exact h₁
  exact one_ne_zero (show (1 : ℂ) = 0 from congrFun (hi hz') 0)

assert_no_sorry surface_transition
#print axioms surface_transition
assert_no_sorry surface_transition_exceptional
#print axioms surface_transition_exceptional

end KAWA.Ruled
