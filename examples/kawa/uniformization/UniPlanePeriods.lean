import UniPlaneDeck
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Periods and fibers for a planar universal cover

Form the period subgroup from the additive deck character of
RiemannDynamics. The subgroup construction is adapted from the
lattice step of Will (Ziang) Li, Uniformization/GenusHyperbolic.lean
(b3fa37cc0f18a23ea66b654ea3f73eb472129010, Apache 2.0).
-/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold RiemannDynamics
open scoped Topology Manifold ContDiff
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
variable [T2Space M] [ConnectedSpace M] (x₀ : M)
  (E : Diffeomorph C C (PathCover x₀) ℂ ω)

/-- The deck representation is a faithful translation action with
discrete image, presented as an additive subgroup of the plane. -/
theorem deck_periods :
    ∃ Λ : AddSubgroup ℂ, DiscreteTopology Λ ∧
    ∃ ψ : Path.Homotopic.Quotient x₀ x₀ → ℂ,
      (∀ γ δ, ψ (γ.trans δ) = ψ γ + ψ δ) ∧ Function.Injective ψ ∧
      (∀ γ pc, E (pathCoverDeck x₀ γ pc) = E pc + ψ γ) ∧
      (Λ : Set ℂ) = range ψ := by
  obtain ⟨ψ,ha,hi,h⟩ := exists_deck_translation x₀ E
  have hz : ψ (Path.Homotopic.Quotient.refl x₀) = 0 := by
    have h₀ := ha (Path.Homotopic.Quotient.refl x₀) (Path.Homotopic.Quotient.refl x₀)
    rw [Path.Homotopic.Quotient.refl_trans] at h₀
    exact add_left_cancel (h₀.symm.trans (add_zero _).symm)
  let Λ : AddSubgroup ℂ := {
    carrier := range ψ
    add_mem' := by
      rintro _ _ ⟨γ,rfl⟩ ⟨δ,rfl⟩
      exact ⟨γ.trans δ,ha γ δ⟩
    zero_mem' := ⟨_,hz⟩
    neg_mem' := by
      rintro _ ⟨γ,rfl⟩
      refine ⟨γ.symm,?_⟩
      have h' := ha γ γ.symm
      rw [Path.Homotopic.Quotient.trans_symm,hz] at h'
      exact eq_neg_of_add_eq_zero_right h'.symm }
  exact ⟨Λ,discreteTopology_deck_translations x₀ E.toHomeomorph ψ h,ψ,ha,hi,h,rfl⟩

/-- The exact fibers, without postulating a lattice or any classification. -/
theorem deck_quotient_fibers :
    ∃ Λ : AddSubgroup ℂ, DiscreteTopology Λ ∧
      ∀ a b, (QuotientAddGroup.mk (E a) : ℂ ⧸ Λ) = QuotientAddGroup.mk (E b) ↔
        pathCoverProj x₀ a = pathCoverProj x₀ b := by
  obtain ⟨Λ,hd,ψ,_,_,he,hΛ⟩ := deck_periods x₀ E
  refine ⟨Λ,hd,fun a b ↦ ?_⟩
  rw [QuotientAddGroup.eq_iff_sub_mem,← SetLike.mem_coe,hΛ,
    eq_comm (a := pathCoverProj x₀ a), pathCoverProj_eq_iff_deck]
  constructor
  · rintro ⟨γ,hγ⟩
    refine ⟨γ,E.injective ?_⟩
    change E (pathCoverDeck x₀ γ b) = E a
    rw [he,hγ,add_comm,sub_add_cancel]
  · rintro ⟨γ,rfl⟩
    exact ⟨γ,by rw [he,add_sub_cancel_left]⟩

end KAWA.Uni
