module

import TorusAtlas
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Torus

open Filter Set
open scoped Manifold ContDiff Topology
local notation "V" => (Fin 1 → ℂ)

variable (Λ : AddSubgroup ℂ) [DiscreteTopology Λ]

example : ConnectedSpace (ℂ ⧸ Λ) := inferInstance
example : T2Space (ℂ ⧸ Λ) := inferInstance
example : IsManifold 𝓘(ℂ, V) ω (ℂ ⧸ Λ) := inferInstance

example (e : Chart 1 (ℂ ⧸ Λ)) (z : V) :
    e.val.symm z = QuotientAddGroup.mk (z 0) :=
  congrFun (chart_symm Λ e) z

example (e f : Chart 1 (ℂ ⧸ Λ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) :
    ∃ a ∈ Λ, f.val ∘ e.val.symm =ᶠ[𝓝 z] fun y ↦ y + (fun _ ↦ a) :=
  transition Λ e f z hz h

example (e f : Chart 1 (ℂ ⧸ Λ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) (v : V) :
    fderiv ℂ (f.val ∘ e.val.symm) z v = v :=
  Torus.change Λ e f z hz h v

/-- Euclidean Hermitian forms pull back compatibly in the quotient atlas. -/
example (e f : Chart 1 (ℂ ⧸ Λ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) (u v : V) (c : ℝ) :
    let d := fderiv ℂ (f.val ∘ e.val.symm) z
    c * (star (d u 0) * d v 0).im = c * (star (u 0) * v 0).im := by
  intro d
  unfold d
  rw [Torus.change Λ e f z hz h u,Torus.change Λ e f z hz h v]

assert_no_sorry KAWA.Torus.projection
#print axioms KAWA.Torus.projection
assert_no_sorry KAWA.Torus.projection_surjective
#print axioms KAWA.Torus.projection_surjective
assert_no_sorry KAWA.Torus.projection_local
#print axioms KAWA.Torus.projection_local
assert_no_sorry KAWA.Torus.instConnected
#print axioms KAWA.Torus.instConnected
assert_no_sorry KAWA.Torus.instCharted
#print axioms KAWA.Torus.instCharted
assert_no_sorry KAWA.Torus.chart_symm
#print axioms KAWA.Torus.chart_symm
assert_no_sorry KAWA.Torus.transition
#print axioms KAWA.Torus.transition
assert_no_sorry KAWA.Torus.instManifold
#print axioms KAWA.Torus.instManifold
assert_no_sorry KAWA.Torus.change
#print axioms KAWA.Torus.change

end KAWA.Torus
