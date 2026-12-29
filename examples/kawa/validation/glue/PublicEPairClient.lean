module

import KAWAGlue
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EPair -/

noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯


variable {c : ℝ} {u v : X → WithBot ℝ}

example (hm : ∀ x, LogModelAt n u x)
    (hl : ∀ x, UpperLeviAt p α c u x) : RegularBound p α c u :=
  regularBound_of_model hm hl

example (h : RegularBound p α c u) (x : X) (hx : u x ≠ ⊥) :
    ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (u y).unbotD 0) x :=
  RegularBound.smooth h x hx

example (hu : RegularBound p α c u) (hv : RegularBound p α c v) :
    ∃ w : X → WithBot ℝ, RegularBound p α c w ∧ (∀ x, u x ≤ w x) ∧
      ∀ x, w x = ⊥ ↔ u x = ⊥ ∧ v x = ⊥ :=
  RegularBound.pair hu hv

example {ι : Type*} (hu : RegularBound p α c u)
    (s : Finset ι) (v : ι → X → WithBot ℝ) (hv : ∀ i ∈ s, RegularBound p α c (v i)) :
    ∃ w : X → WithBot ℝ, RegularBound p α c w ∧ (∀ x, u x ≤ w x) ∧
      ∀ x, w x = ⊥ ↔ u x = ⊥ ∧ ∀ i ∈ s, v i x = ⊥ :=
  RegularBound.finite_inter hu s v hv

assert_no_sorry KAWA.CT.regularBound_of_model
#print axioms KAWA.CT.regularBound_of_model
assert_no_sorry KAWA.CT.RegularBound.smooth
#print axioms KAWA.CT.RegularBound.smooth
assert_no_sorry KAWA.CT.RegularBound.pair
#print axioms KAWA.CT.RegularBound.pair
assert_no_sorry KAWA.CT.RegularBound.finite_inter
#print axioms KAWA.CT.RegularBound.finite_inter
assert_no_sorry KAWA.CT.RegularBound
#print axioms KAWA.CT.RegularBound

end KAWA.CT
