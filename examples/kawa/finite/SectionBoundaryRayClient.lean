module

import SectionBoundaryRay
import SectionWeightedTransfer
import Mathlib.Util.AssertNoSorry

/-! # The boundary ray in the explicit and arbitrary big nef cases -/

noncomputable section
namespace KAWA.Ruled
open scoped Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example {q α : ↥(closedForms 2 Surface)} (h : IsKahler q)
    (hn : IsNef 2 Surface (classOf 2 Surface α)) (hs : 0 < topPowerIntegral h α)
    (hc : classOf 2 Surface α ∉ kahlerCone 2 Surface) :
    ∃ r : ℝ, 0 < r ∧ classOf 2 Surface ((2*r) • ambientForm) = classOf 2 Surface α :=
  nef_big_boundary_ray h hn hs hc

example {q α : ↥(closedForms 2 Surface)} (h : IsKahler q)
    (hb : IsNefAndBig h (classOf 2 Surface α))
    (hc : classOf 2 Surface α ∉ kahlerCone 2 Surface) :
    ∃ (r : ℝ) (u : FunR), 0 < r ∧ (2*r) • ambientForm = α + ddC 2 Surface u ∧
      (∀ x, u x ≤ 0) ∧
      ∀ x, poleLog r x + (u x : WithBot ℝ) = ⊥ ↔ x ∈ Set.range exceptional := by
  obtain ⟨r,hr,he⟩ := nef_big_boundary_ray h hb.1 ((isNefAndBig_iff h hb.1).mp hb) hc
  obtain ⟨u,hu,hn⟩ := nonpositive_change he
  exact ⟨r,u,hr,hu,hn,(shifted_pole_properties h hr u hn).2.2.1⟩

example :
    ∃ (q : ↥(closedForms 2 Surface)) (h : IsKahler q) (r : ℝ),
      let T := 1 / (2 * Real.pi)
      0 < r ∧ classOf 2 Surface ((2*r) • ambientForm) =
        classOf 2 Surface (q - T • ricciForm q h) := by
  obtain ⟨q,h,hq⟩ := example_4_2_initial
  obtain ⟨_,_,he,_,hsq,hb,hk,_⟩ := example_4_2_flow q h hq
  obtain ⟨r,hr,h'⟩ := nef_big_boundary_ray h (he.symm ▸ hb.1)
    (hsq.symm ▸ (zero_lt_one : (0 : ℝ) < 1)) (he.symm ▸ hk)
  exact ⟨q,h,r,hr,h'⟩

assert_no_sorry nef_big_boundary_ray
#print axioms nef_big_boundary_ray

end KAWA.Ruled
