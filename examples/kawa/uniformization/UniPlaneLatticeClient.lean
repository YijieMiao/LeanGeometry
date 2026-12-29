import UniPlaneLattice
import Mathlib.Util.AssertNoSorry

/-! # The two periods give a real basis and generate the group integrally -/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold RiemannDynamics
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (Λ : AddSubgroup ℂ) [CompactSpace (ℂ ⧸ Λ)] [DiscreteTopology Λ] :
    ∃ b : Module.Basis (Fin 2) ℝ ℂ, Submodule.span ℤ (range b) = Λ.toIntSubmodule := by
  have : IsZLattice ℝ Λ.toIntSubmodule := isZLattice_of_torus_compact Λ
  have := ZLattice.module_finite ℝ Λ.toIntSubmodule
  have := ZLattice.module_free ℝ Λ.toIntSubmodule
  let b := Module.finBasisOfFinrankEq ℤ Λ.toIntSubmodule (torus_finrank Λ)
  exact ⟨b.ofZLatticeBasis ℝ Λ.toIntSubmodule,b.ofZLatticeBasis_span ℝ Λ.toIntSubmodule⟩

example {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
    [T2Space X] [ConnectedSpace X] [CompactSpace X]
    (x : X) (p : letI := scalarCharted X; Diffeomorph C C (PathCover x) ℂ ω) :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
      IsZLattice ℝ Λ.toIntSubmodule ∧ Module.finrank ℤ Λ.toIntSubmodule = 2 ∧
      CompactSpace (ℂ ⧸ Λ) ∧ Nonempty (Diffeomorph J J X (ℂ ⧸ Λ) ω) := by
  obtain ⟨Λ,hd,hc,h⟩ := plane_torus_vector x p
  exact ⟨Λ,hd,isZLattice_of_torus_compact Λ,torus_finrank Λ,hc,h⟩

end KAWA.Uni

assert_no_sorry KAWA.Uni.torus_span_top
assert_no_sorry KAWA.Uni.torus_int_discrete
assert_no_sorry KAWA.Uni.isZLattice_of_torus_compact
assert_no_sorry KAWA.Uni.torus_finrank

#print axioms KAWA.Uni.torus_span_top
#print axioms KAWA.Uni.torus_int_discrete
#print axioms KAWA.Uni.isZLattice_of_torus_compact
#print axioms KAWA.Uni.torus_finrank
