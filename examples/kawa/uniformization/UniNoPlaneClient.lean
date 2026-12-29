import UniNoPlane
import UniModel
import Mathlib.Util.AssertNoSorry

/-! # Plane exclusion for a topological surface with either dimension-one model -/

namespace KAWA.Uni
open RiemannDynamics
open scoped Manifold ContDiff

example (L : Submodule ℤ ℂ) [DiscreteTopology L] (ν : ↥L →ₗ[ℤ] (Fin 3 → ℤ)) :
    ¬ Function.Surjective ν := no_plane_lattice_surjection L ν

variable {X : Type*} [TopologicalSpace X] {g : ℕ} [NeZero g]

section Scalar

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

example [T2Space X] [ConnectedSpace X] (x : X) (μ : Path.Homotopic.Quotient x x → (Fin 3 → ℤ))
    (hm : ∀ a b, μ (a.trans b) = μ a + μ b) (hs : Function.Surjective μ) :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (PathCover x) ℂ ω) :=
  no_plane_of_surjection x ⟨μ,hm,hs⟩

example (e : X ≃ₜ GenusSurface g) (hg : 2 ≤ g) :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (PathCover (e.symm (vertexPoint g))) ℂ ω) :=
  genus_no_plane e hg

end Scalar

example [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) ω X]
    (e : X ≃ₜ GenusSurface g) (hg : 2 ≤ g) :
    letI := scalarCharted X
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (PathCover (e.symm (vertexPoint g))) ℂ ω) := by
  let := scalarCharted X
  let : IsManifold 𝓘(ℂ) ω X := scalarManifold X
  exact genus_no_plane e hg

assert_no_sorry no_plane_lattice_surjection
assert_no_sorry no_plane_of_surjection
assert_no_sorry genus_no_plane

#print axioms no_plane_lattice_surjection
#print axioms no_plane_of_surjection
#print axioms genus_no_plane

end KAWA.Uni
