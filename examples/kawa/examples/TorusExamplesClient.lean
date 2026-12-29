module

import TorusExamples
import TorusFlow
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Torus
open Set Complex
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Torus.entire_lift
assert_no_sorry KAWA.Torus.affine_lift
assert_no_sorry KAWA.Torus.injective_lattice
assert_no_sorry KAWA.Torus.rectangleBasis
assert_no_sorry KAWA.Torus.rectangleBasis_eq
assert_no_sorry KAWA.Torus.compact_basis_quotient
assert_no_sorry KAWA.Torus.square_rectangle_no_injection
assert_no_sorry KAWA.Torus.non_biholomorphic_tori

variable (Λ Γ : AddSubgroup ℂ) [DiscreteTopology Λ] [DiscreteTopology Γ]

example (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ) (hf : MDifferentiable J J f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, (QuotientAddGroup.mk (F z) : ℂ ⧸ Γ) = f (QuotientAddGroup.mk z) :=
  entire_lift Λ Γ f hf

example [CompactSpace (ℂ ⧸ Λ)] (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ) (hf : MDifferentiable J J f) :
    ∃ a b : ℂ, ∀ z : ℂ, f (QuotientAddGroup.mk z) = QuotientAddGroup.mk (a * z + b) :=
  affine_lift Λ Γ f hf

example [CompactSpace (ℂ ⧸ Λ)] (e : (ℂ ⧸ Λ) ≃ (ℂ ⧸ Γ)) (h : MDifferentiable J J e) :
    ∃ a : ℂ, ∀ z : ℂ, z ∈ Λ ↔ a * z ∈ Γ :=
  injective_lattice Λ Γ e h e.injective

local notation "A" => (Submodule.toAddSubgroup (Submodule.span ℤ (range basisOneI)))
local notation "B" => (Submodule.toAddSubgroup (Submodule.span ℤ (range rectangleBasis)))

example : ⇑rectangleBasis = ![(1 : ℂ),2 * I] := rectangleBasis_eq

example : CompactSpace (ℂ ⧸ A) ∧ CompactSpace (ℂ ⧸ B) ∧
    ¬ ∃ e : (ℂ ⧸ A) ≃ (ℂ ⧸ B), MDifferentiable J J e ∧ MDifferentiable J J e.symm :=
  non_biholomorphic_tori

example (f : (ℂ ⧸ A) → ℂ ⧸ B) (hf : MDifferentiable J J f) :
    ¬ Function.Injective f := square_rectangle_no_injection f hf

example : ∃ (_ha : CompactSpace (ℂ ⧸ A)) (_hb : CompactSpace (ℂ ⧸ B)),
    (∃ a : ↥(closedForms 1 (ℂ ⧸ A)), IsKahler a ∧ ∃ w, IsForwardMaximal a w ⊤) ∧
    (∃ b : ↥(closedForms 1 (ℂ ⧸ B)), IsKahler b ∧ ∃ v, IsForwardMaximal b v ⊤) := by
  obtain ⟨ha,hb,_⟩ := non_biholomorphic_tori
  obtain ⟨a,hka,_,_,hfta⟩ := torus_flow A 1 zero_lt_one
  obtain ⟨b,hkb,_,_,hftb⟩ := torus_flow B 1 zero_lt_one
  obtain ⟨_,_,w,hw,_⟩ := hfta a hka
  obtain ⟨_,_,v,hv,_⟩ := hftb b hkb
  exact ⟨ha,hb,⟨a,hka,w,hw⟩,⟨b,hkb,v,hv⟩⟩

end KAWA.Torus
