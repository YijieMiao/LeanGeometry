module

import SectionLocalEquation
import Mathlib.Util.AssertNoSorry

/-! # Testing the regular patches needed for integration over surface subsets -/

noncomputable section
namespace KAWA
open Set Filter IsManifold
open scoped Manifold ContDiff Topology

assert_no_sorry analyticAt_of_differentiableOn_surface
#print axioms analyticAt_of_differentiableOn_surface
assert_no_sorry IsIrreducibleAnalyticSubvariety.other_point
#print axioms IsIrreducibleAnalyticSubvariety.other_point
assert_no_sorry IsIrreducibleAnalyticSubvariety.nontrivial_iff_infinite
#print axioms IsIrreducibleAnalyticSubvariety.nontrivial_iff_infinite
assert_no_sorry analytic_surface_patch
#print axioms analytic_surface_patch

local notation "V" => (Fin 2 → ℂ)

example (f : V → ℂ) {D : Set V} (u : V) (hf : DifferentiableOn ℂ f D) (h : D ∈ 𝓝 u) :
    AnalyticAt ℂ f u :=
  analyticAt_of_differentiableOn_surface hf h

section ArbitraryDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M] {Z : Set M}

example (hZ : IsIrreducibleAnalyticSubvariety E Z) : Z.Nontrivial ↔ Z.Infinite :=
  hZ.nontrivial_iff_infinite

example (hZ : IsIrreducibleAnalyticSubvariety E Z) (hn : Z.Nontrivial)
    (x : M) (hx : x ∈ Z) (U : Set M) (hu : U ∈ 𝓝 x) : ∃ y ∈ Z, y ∈ U ∧ y ≠ x :=
  hZ.other_point hn hx hu

end ArbitraryDimension

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X]
  [T2Space X] [CompactSpace X] {Z U : Set X}

example (hz : IsIrreducibleAnalyticSubvariety V Z) (hn : Z.Nontrivial)
    (hu : IsOpen U) (hm : (Z ∩ U).Nonempty) :
    ∃ (e : OpenPartialHomeomorph X V) (p : X), e ∈ maximalAtlas 𝓘(ℂ,V) ω X ∧
      p ∈ e.source ∧ p ∈ Z ∧ e.source ⊆ U ∧
      (e.source ⊆ Z ∨ ∀ x ∈ e.source, x ∈ Z ↔ e x 1 = 0) :=
  analytic_surface_patch hz hn hu hm

example (hz : IsIrreducibleAnalyticSubvariety V Z) (hn : Z.Infinite)
    (p : X) (hp : p ∈ Z) (hu : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph X V, e ∈ maximalAtlas 𝓘(ℂ,V) ω X ∧
      (Z ∩ e.source).Nonempty ∧ e.source ⊆ U ∧
      (e.source ⊆ Z ∨ ∀ x ∈ e.source, x ∈ Z ↔ e x 1 = 0) := by
  obtain ⟨W,hw,ho,hp'⟩ := mem_nhds_iff.mp hu
  obtain ⟨e,x,he,hx,hxz,hs,ha⟩ :=
    analytic_surface_patch hz (hz.nontrivial_iff_infinite.mpr hn) ho ⟨p,hp,hp'⟩
  exact ⟨e,he,⟨x,hxz,hx⟩,hs.trans hw,ha⟩

end KAWA
