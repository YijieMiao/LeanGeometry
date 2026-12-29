module

import ENoIsolated
import Mathlib.Util.AssertNoSorry

/-! # Removing finitely many points from the null locus -/

namespace KAWA.CT
open Set Filter
open scoped Manifold ContDiff Topology

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "Q" => (Fin n → ℂ)

example {V : Set X} (hm : 0 < m) (hV : IsIrreducibleAnalyticSubvariety Q V)
    (hr : (regularPart (n := n) m V).Nonempty) : Perfect V :=
  perfect_of_positive_regularPart hm hV hr

example {α : ↥(closedForms n X)} {x : X} (hx : x ∈ integralNull α)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ (m : ℕ) (V : Set X), 0 < m ∧ IsIrreducibleAnalyticSubvariety Q V ∧
      (regularPart (n := n) m V).Nonempty ∧ regularIntegral m V α = 0 ∧
      x ∈ V ∧ V ⊆ integralNull α ∧ ∃ y ∈ U ∩ V, y ≠ x :=
  integralNull_no_isolated hx hU

example (α : ↥(closedForms n X)) : Preperfect (integralNull α) :=
  integralNull_preperfect α

-- The other null points can avoid an arbitrary prescribed finite set.
example (α : ↥(closedForms n X)) {S : Set X} (hS : S.Finite) :
    closure (integralNull α \ S) = closure (integralNull α) := by
  refine Subset.antisymm (closure_mono sdiff_subset) (closure_minimal ?_ isClosed_closure)
  intro x hx
  apply mem_closure_iff.mpr
  intro U ho hu
  have hn : (S \ {x})ᶜ ∈ 𝓝 x :=
    (hS.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨y,⟨⟨hy,haway⟩,hnull⟩,hne⟩ :=
    preperfect_iff_nhds.mp (integralNull_preperfect α) x hx _ (inter_mem (ho.mem_nhds hu) hn)
  exact ⟨y,hy,hnull,fun hs ↦ haway ⟨hs,hne⟩⟩

assert_no_sorry KAWA.CT.perfect_of_positive_regularPart
assert_no_sorry KAWA.CT.integralNull_no_isolated
assert_no_sorry KAWA.CT.integralNull_preperfect
#print axioms KAWA.CT.perfect_of_positive_regularPart
#print axioms KAWA.CT.integralNull_no_isolated
#print axioms KAWA.CT.integralNull_preperfect

end KAWA.CT
