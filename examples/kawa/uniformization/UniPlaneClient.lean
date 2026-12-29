import UniPlane
import TorusTransfer
import Mathlib.Util.AssertNoSorry

/-! # The period group, analytic descent, and a compact curve flow -/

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
open scoped ENNReal
variable [T2Space M] [ConnectedSpace M] (x₀ : M)
  (E : Diffeomorph C C (PathCover x₀) ℂ ω)

example :
    ∃ Λ : AddSubgroup ℂ, DiscreteTopology Λ ∧
    ∃ ψ : Path.Homotopic.Quotient x₀ x₀ → ℂ,
      (∀ γ δ, ψ (γ.trans δ) = ψ γ + ψ δ) ∧ Function.Injective ψ ∧
      (∀ γ pc, E (pathCoverDeck x₀ γ pc) = E pc + ψ γ) ∧
      (Λ : Set ℂ) = range ψ :=
  deck_periods x₀ E

example :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
      ∃ f : Diffeomorph C J M (ℂ ⧸ Λ) ω,
        ∀ a, f (pathCoverProj x₀ a) = QuotientAddGroup.mk (E a) :=
  plane_torus_comm x₀ E

include E in
example [CompactSpace M] : ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
    CompactSpace (ℂ ⧸ Λ) ∧ Nonempty (Diffeomorph C J M (ℂ ⧸ Λ) ω) :=
  plane_torus x₀ E

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  (x : X) (p : letI := scalarCharted X; Diffeomorph C C (PathCover x) ℂ ω)
include p

example : ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
    CompactSpace (ℂ ⧸ Λ) ∧ Nonempty (Diffeomorph J J X (ℂ ⧸ Λ) ω) :=
  plane_torus_vector x p

example (a : ↥(closedForms 1 X)) (ha : IsKahler a) :
    firstChernClass a ha = 0 ∧ flowTime a = ⊤ ∧
      ∃ w, IsForwardMaximal a w ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
        classOf 1 X (w t) = classOf 1 X a ∧ flowVol ha w t = kahlerMetricVolume ha := by
  obtain ⟨Λ,hd,hc,⟨f⟩⟩ := plane_torus_vector x p
  obtain ⟨_,_,_,_,_,_,_,h⟩ := torus_flow_transfer Λ f 1 one_pos
  exact h a ha

end KAWA.Uni

assert_no_sorry RiemannDynamics.eq_affine_of_differentiable_of_injective
assert_no_sorry RiemannDynamics.pathCoverDeck_id_of_fixed
assert_no_sorry RiemannDynamics.isQuotientMap_pathCoverProj
assert_no_sorry RiemannDynamics.pathCoverProj_eq_iff_deck
assert_no_sorry RiemannDynamics.affine_isTranslation_of_fixedPointFree
assert_no_sorry RiemannDynamics.exists_deck_translation
assert_no_sorry RiemannDynamics.discreteTopology_deck_translations
assert_no_sorry KAWA.Uni.pathCoverProj_smooth
assert_no_sorry KAWA.Uni.pathCover_local_section
assert_no_sorry KAWA.Uni.descend_analytic
assert_no_sorry KAWA.Uni.deck_periods
assert_no_sorry KAWA.Uni.deck_quotient_fibers
assert_no_sorry KAWA.Uni.torus_projection_smooth
assert_no_sorry KAWA.Uni.torus_local_section
assert_no_sorry KAWA.Uni.plane_torus_comm
assert_no_sorry KAWA.Uni.plane_torus
assert_no_sorry KAWA.Uni.plane_torus_vector

#print axioms RiemannDynamics.eq_affine_of_differentiable_of_injective
#print axioms RiemannDynamics.pathCoverDeck_id_of_fixed
#print axioms RiemannDynamics.isQuotientMap_pathCoverProj
#print axioms RiemannDynamics.pathCoverProj_eq_iff_deck
#print axioms RiemannDynamics.affine_isTranslation_of_fixedPointFree
#print axioms RiemannDynamics.exists_deck_translation
#print axioms RiemannDynamics.discreteTopology_deck_translations
#print axioms KAWA.Uni.pathCoverProj_smooth
#print axioms KAWA.Uni.pathCover_local_section
#print axioms KAWA.Uni.descend_analytic
#print axioms KAWA.Uni.deck_periods
#print axioms KAWA.Uni.deck_quotient_fibers
#print axioms KAWA.Uni.torus_projection_smooth
#print axioms KAWA.Uni.torus_local_section
#print axioms KAWA.Uni.plane_torus_comm
#print axioms KAWA.Uni.plane_torus
#print axioms KAWA.Uni.plane_torus_vector
