import UniWinding
import Mathlib.Util.AssertNoSorry

/-! # The topological genus hypothesis gives three independent winding numbers -/

noncomputable section
namespace KAWA.Uni
open RiemannDynamics
variable {g : ℕ} [NeZero g] {X : Type*} [TopologicalSpace X]
variable (e : X ≃ₜ GenusSurface g) (hg : 2 ≤ g)

example : CompactSpace (GenusSurface g) := inferInstance
example : ConnectedSpace (GenusSurface g) := inferInstance
example : T2Space (GenusSurface g) := inferInstance

include hg

example :
    ∃ γ : Fin 3 → Path (e.symm (vertexPoint g)) (e.symm (vertexPoint g)),
    ∃ w : Fin 3 → X → ℂ, ∃ hw : ∀ j, Continuous (w j),
      ∃ hw0 : ∀ j x, w j x ≠ 0,
      ∀ j j' : Fin 3,
        loopWinding (e.symm (vertexPoint g)) (hw j) (fun x ↦ hw0 j x) ⟦γ j'⟧ =
          if j = j' then 1 else 0 := genus_windings e hg

example :
    ∃ x : X, Infinite (Path.Homotopic.Quotient x x) ∧
      ∃ μ : Path.Homotopic.Quotient x x → (Fin 3 → ℤ),
        (∀ a b, μ (a.trans b) = μ a + μ b) ∧ Function.Surjective μ :=
  ⟨e.symm (vertexPoint g),genus_infinite e hg,genus_surjection e hg⟩

example : ∃ (x : X) (w : X → ℂ) (hw : Continuous w) (hn : ∀ z, w z ≠ 0)
    (γ : Path.Homotopic.Quotient x x), loopWinding x hw hn γ = 1 := by
  obtain ⟨γ,w,hw,hn,he⟩ := genus_windings e hg
  exact ⟨_,w 0,hw 0,hn 0,⟦γ 0⟧,by simpa using he 0 0⟩

end KAWA.Uni

assert_no_sorry RiemannDynamics.ClosedDisc
assert_no_sorry RiemannDynamics.polyVertex
assert_no_sorry RiemannDynamics.arcPoint
assert_no_sorry RiemannDynamics.sidePairing
assert_no_sorry RiemannDynamics.sidePairing_arcPoint
assert_no_sorry RiemannDynamics.sidePairing_involutive
assert_no_sorry RiemannDynamics.norm_sidePairing
assert_no_sorry RiemannDynamics.polyVertex_periodic
assert_no_sorry RiemannDynamics.arcPoint_periodic
assert_no_sorry RiemannDynamics.sidePairing_periodic
assert_no_sorry RiemannDynamics.arcPoint_zero
assert_no_sorry RiemannDynamics.arcPoint_one
assert_no_sorry RiemannDynamics.IsPolyVertex
assert_no_sorry RiemannDynamics.pairGraph
assert_no_sorry RiemannDynamics.arcPoint_inj
assert_no_sorry RiemannDynamics.arcPoint_eq_iff
assert_no_sorry RiemannDynamics.arc_inter_arc
assert_no_sorry RiemannDynamics.genusRel
assert_no_sorry RiemannDynamics.pairGraph_vertex_iff
assert_no_sorry RiemannDynamics.mem_pairGraph_unique
assert_no_sorry RiemannDynamics.genusRel_equivalence
assert_no_sorry RiemannDynamics.genusSetoid
assert_no_sorry RiemannDynamics.GenusSurface
assert_no_sorry RiemannDynamics.isClosed_genusRel
assert_no_sorry RiemannDynamics.t2Space_quotient_of_isClosed_setoidGraph
assert_no_sorry RiemannDynamics.polyVertex_mem_closedBall
assert_no_sorry RiemannDynamics.vertexPoint
assert_no_sorry RiemannDynamics.instTopologicalSpaceClosedDisc
assert_no_sorry RiemannDynamics.instCompactSpaceClosedDisc
assert_no_sorry RiemannDynamics.instT2SpaceClosedDisc
assert_no_sorry RiemannDynamics.instPathConnectedSpaceClosedDisc
assert_no_sorry RiemannDynamics.instNonemptyClosedDisc
assert_no_sorry RiemannDynamics.instTopologicalSpaceGenusSurface
assert_no_sorry RiemannDynamics.instCompactSpaceGenusSurface
assert_no_sorry RiemannDynamics.instPathConnectedSpaceGenusSurface
assert_no_sorry RiemannDynamics.instConnectedSpaceGenusSurface
assert_no_sorry RiemannDynamics.instNonemptyGenusSurface
assert_no_sorry RiemannDynamics.instT2SpaceGenusSurface
assert_no_sorry RiemannDynamics.loopWinding
assert_no_sorry RiemannDynamics.loopWinding_mk
assert_no_sorry RiemannDynamics.loopWinding_trans
assert_no_sorry RiemannDynamics.infinite_loopClasses_of_loopWinding_ne_zero
assert_no_sorry RiemannDynamics.norm_arcPoint
assert_no_sorry RiemannDynamics.descendToGenus
assert_no_sorry RiemannDynamics.continuous_descendToGenus
assert_no_sorry RiemannDynamics.edgeLoop
assert_no_sorry RiemannDynamics.exists_winding_functionals
assert_no_sorry RiemannDynamics.exists_pi1_surjection_zpow3
assert_no_sorry KAWA.Uni.winding_transport
assert_no_sorry KAWA.Uni.loopMap
assert_no_sorry KAWA.Uni.loopMap_surjective
assert_no_sorry KAWA.Uni.loopMap_trans
assert_no_sorry KAWA.Uni.genus_windings
assert_no_sorry KAWA.Uni.genus_surjection
assert_no_sorry KAWA.Uni.genus_infinite

#print axioms RiemannDynamics.ClosedDisc
#print axioms RiemannDynamics.polyVertex
#print axioms RiemannDynamics.arcPoint
#print axioms RiemannDynamics.sidePairing
#print axioms RiemannDynamics.sidePairing_arcPoint
#print axioms RiemannDynamics.sidePairing_involutive
#print axioms RiemannDynamics.norm_sidePairing
#print axioms RiemannDynamics.polyVertex_periodic
#print axioms RiemannDynamics.arcPoint_periodic
#print axioms RiemannDynamics.sidePairing_periodic
#print axioms RiemannDynamics.arcPoint_zero
#print axioms RiemannDynamics.arcPoint_one
#print axioms RiemannDynamics.IsPolyVertex
#print axioms RiemannDynamics.pairGraph
#print axioms RiemannDynamics.arcPoint_inj
#print axioms RiemannDynamics.arcPoint_eq_iff
#print axioms RiemannDynamics.arc_inter_arc
#print axioms RiemannDynamics.genusRel
#print axioms RiemannDynamics.pairGraph_vertex_iff
#print axioms RiemannDynamics.mem_pairGraph_unique
#print axioms RiemannDynamics.genusRel_equivalence
#print axioms RiemannDynamics.genusSetoid
#print axioms RiemannDynamics.GenusSurface
#print axioms RiemannDynamics.isClosed_genusRel
#print axioms RiemannDynamics.t2Space_quotient_of_isClosed_setoidGraph
#print axioms RiemannDynamics.polyVertex_mem_closedBall
#print axioms RiemannDynamics.vertexPoint
#print axioms RiemannDynamics.instTopologicalSpaceClosedDisc
#print axioms RiemannDynamics.instCompactSpaceClosedDisc
#print axioms RiemannDynamics.instT2SpaceClosedDisc
#print axioms RiemannDynamics.instPathConnectedSpaceClosedDisc
#print axioms RiemannDynamics.instNonemptyClosedDisc
#print axioms RiemannDynamics.instTopologicalSpaceGenusSurface
#print axioms RiemannDynamics.instCompactSpaceGenusSurface
#print axioms RiemannDynamics.instPathConnectedSpaceGenusSurface
#print axioms RiemannDynamics.instConnectedSpaceGenusSurface
#print axioms RiemannDynamics.instNonemptyGenusSurface
#print axioms RiemannDynamics.instT2SpaceGenusSurface
#print axioms RiemannDynamics.loopWinding
#print axioms RiemannDynamics.loopWinding_mk
#print axioms RiemannDynamics.loopWinding_trans
#print axioms RiemannDynamics.infinite_loopClasses_of_loopWinding_ne_zero
#print axioms RiemannDynamics.norm_arcPoint
#print axioms RiemannDynamics.descendToGenus
#print axioms RiemannDynamics.continuous_descendToGenus
#print axioms RiemannDynamics.edgeLoop
#print axioms RiemannDynamics.exists_winding_functionals
#print axioms RiemannDynamics.exists_pi1_surjection_zpow3
#print axioms KAWA.Uni.winding_transport
#print axioms KAWA.Uni.loopMap
#print axioms KAWA.Uni.loopMap_surjective
#print axioms KAWA.Uni.loopMap_trans
#print axioms KAWA.Uni.genus_windings
#print axioms KAWA.Uni.genus_surjection
#print axioms KAWA.Uni.genus_infinite
