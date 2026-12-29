import UniCompact
import UniSphereTopology
import UniAbelianPath
import UniPlane
import UniPlaneLattice
import UniNoPlane
import RiemannDynamics.Uniformization.Trichotomy
import RiemannDynamics.Uniformization.CoverCountable

/-!
# Uniformization with prescribed topological surface

For the three topological types in KAWA Examples 3.12–3.14 the given
complex structure is arbitrary. No conformal identification is assumed.
-/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
  [CompactSpace X] [T2Space X]

/-- A compact simply connected Riemann surface is the Riemann sphere. -/
theorem uniformize_compact [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph J J X (OnePoint ℂ) ω) := by
  let := scalarCharted X
  let := scalarManifold X
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  exact compact_vector_sphere (exists_diffeomorph_opens_sphere_of_simplyConnected X)

/-- A homeomorphism suffices to recognize the genus zero case. -/
theorem uniformize_zero (e : X ≃ₜ OnePoint ℂ) :
    Nonempty (Diffeomorph J J X (OnePoint ℂ) ω) := by
  let := sphere_of_homeomorph e
  exact uniformize_compact

/-- The path cover of a compact connected curve satisfies all the hypotheses
of uniformization, including second countability. -/
theorem cover_trichotomy [ConnectedSpace X] (x : X) :
    letI := scalarCharted X
    Nonempty (Diffeomorph C C (PathCover x) ↥unitOpenDisk ω) ∨
      Nonempty (Diffeomorph C C (PathCover x) ℂ ω) ∨
        Nonempty (Diffeomorph C C (PathCover x) (OnePoint ℂ) ω) := by
  let := scalarCharted X
  let := scalarManifold X
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  let := secondCountableTopology_pathCover x
  let := t2space_pathCover x
  let := simplyConnectedSpace_pathCover x
  exact uniformization_trichotomy (PathCover x)

/-- The plane gives a discrete cocompact rank-two lattice in genus one. -/
theorem uniformize_one (e : X ≃ₜ Circle × Circle) :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ, ∃ _ : CompactSpace (ℂ ⧸ Λ),
      IsZLattice ℝ Λ.toIntSubmodule ∧ Module.finrank ℤ Λ.toIntSubmodule = 2 ∧
        Nonempty (Diffeomorph J J X (ℂ ⧸ Λ) ω) := by
  let : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  let x := e.symm (1,1)
  let := scalarCharted X
  let := scalarManifold X
  rcases cover_trichotomy x with h | hp | h
  · exact (torus_no_disk e x h).elim
  · obtain ⟨E⟩ := hp
    obtain ⟨Λ,hd,hc,hg⟩ := plane_torus_vector x E
    exact ⟨Λ,hd,hc,isZLattice_of_torus_compact Λ,torus_finrank Λ,hg⟩
  · exact (torus_no_sphere e x h).elim

/-- Winding numbers eliminate the plane, and infinitely many homotopy classes
eliminate the sphere. No particular atlas on the polygon quotient is used. -/
theorem uniformize_higher {g : ℕ} [NeZero g] (e : X ≃ₜ GenusSurface g) (hg : 2 ≤ g) :
    letI := scalarCharted X
    Nonempty (Diffeomorph C C (PathCover (e.symm (vertexPoint g))) ↥unitOpenDisk ω) := by
  let : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  let := scalarCharted X
  let := scalarManifold X
  rcases cover_trichotomy (e.symm (vertexPoint g)) with h | h | h
  · exact h
  · exact (genus_no_plane e hg h).elim
  · exact (path_cover_no_compact _ (genus_infinite e hg) h).elim

end KAWA.Uni
