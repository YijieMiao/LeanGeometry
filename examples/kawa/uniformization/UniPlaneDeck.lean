/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import UniPlaneAffine
import RiemannDynamics.Uniformization.Perron.PathCover

/-! # The group of deck translations

Extracted and adapted for Lean 4.36 from Will (Ziang) Li, RiemannDynamics
b3fa37cc0f18a23ea66b654ea3f73eb472129010, Uniformization/Fuchsian.lean
and Uniformization/GenusHyperbolic.lean. Only the lemmas for arbitrary
surfaces are included.
-/

open Metric Topology Filter TopologicalSpace OnePoint
open scoped Manifold ContDiff unitInterval

namespace RiemannDynamics

set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- **A deck transformation with a fixed point is the identity**: the loop
class is cancelled by the fixed path class, and precomposition by the trivial
class fixes every point. -/
theorem pathCoverDeck_id_of_fixed {M : Type*} [TopologicalSpace M] (x₀ : M)
    (γ : Path.Homotopic.Quotient x₀ x₀) {pc : PathCover x₀}
    (h : pathCoverDeck x₀ γ pc = pc) :
    ∀ qc : PathCover x₀, pathCoverDeck x₀ γ qc = qc := by
  intro qc
  have h' : (⟨pc.pt, γ.trans pc.cls⟩ : PathCover x₀) = ⟨pc.pt, pc.cls⟩ := h
  rw [PathCover.mk.injEq] at h'
  have h1 : γ.trans pc.cls = pc.cls := eq_of_heq h'.2
  have hγ : γ = Path.Homotopic.Quotient.refl x₀ :=
    calc γ = γ.trans (Path.Homotopic.Quotient.refl x₀) :=
          (Path.Homotopic.Quotient.trans_refl γ).symm
      _ = γ.trans (pc.cls.trans pc.cls.symm) := by
          rw [Path.Homotopic.Quotient.trans_symm]
      _ = (γ.trans pc.cls).trans pc.cls.symm :=
          (Path.Homotopic.Quotient.trans_assoc γ pc.cls pc.cls.symm).symm
      _ = pc.cls.trans pc.cls.symm := by rw [h1]
      _ = Path.Homotopic.Quotient.refl x₀ := Path.Homotopic.Quotient.trans_symm pc.cls
  rw [hγ]
  change (⟨qc.pt, (Path.Homotopic.Quotient.refl x₀).trans qc.cls⟩ : PathCover x₀) = qc
  exact congrArg (PathCover.mk qc.pt) (Path.Homotopic.Quotient.refl_trans qc.cls)

variable {M : Type*} [TopologicalSpace M]

/-- The projection of the path cover is a quotient map. -/
theorem isQuotientMap_pathCoverProj (x₀ : M) [ChartedSpace ℂ M] [ConnectedSpace M] :
    IsQuotientMap (pathCoverProj x₀) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  exact (pathCoverProj_isCoveringMap x₀).isQuotientMap
    fun y => ⟨⟨y, ⟦PathConnectedSpace.somePath x₀ y⟧⟩, rfl⟩

/-- Fibers of the path cover projection are exactly the deck orbits. -/
theorem pathCoverProj_eq_iff_deck (x₀ : M) [ChartedSpace ℂ M] (pc qc : PathCover x₀) :
    pathCoverProj x₀ pc = pathCoverProj x₀ qc
      ↔ ∃ γ : Path.Homotopic.Quotient x₀ x₀, pathCoverDeck x₀ γ pc = qc := by
  constructor
  · exact pathCoverDeck_transitive x₀ pc qc
  · rintro ⟨γ, rfl⟩
    exact (pathCoverProj_deck x₀ γ pc).symm

/-- A fixed-point-free affine map of the plane is a translation. -/
theorem affine_isTranslation_of_fixedPointFree {a b : ℂ}
    (h : ∀ z : ℂ, a * z + b ≠ z) : a = 1 := by
  by_contra ha
  have h1 : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun hcon => ha hcon.symm
  apply h (b / (1 - a))
  field_simp
  ring

/-- **Deck maps are translations** under a biholomorphism `PathCover x₀ ≃ ℂ`: each
conjugated deck map is an injective entire self-map of the plane, hence affine, and
fixed-point-free unless trivial, hence a translation; the translation constants are
additive in the loop class and injective. -/
theorem exists_deck_translation {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) ω N] [T2Space N] [ConnectedSpace N] (x₀ : N)
    (E : PathCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) :
    ∃ ψ : Path.Homotopic.Quotient x₀ x₀ → ℂ,
      (∀ γ δ : Path.Homotopic.Quotient x₀ x₀, ψ (γ.trans δ) = ψ γ + ψ δ) ∧
      Function.Injective ψ ∧
      ∀ (γ : Path.Homotopic.Quotient x₀ x₀) (pc : PathCover x₀),
        E (pathCoverDeck x₀ γ pc) = E pc + ψ γ := by
  classical
  -- Each deck map conjugates to a translation of the plane.
  have hex : ∀ γ : Path.Homotopic.Quotient x₀ x₀, ∃ c : ℂ,
      ∀ pc : PathCover x₀, E (pathCoverDeck x₀ γ pc) = E pc + c := by
    intro γ
    obtain ⟨D, hD⟩ := exists_pathCoverDeck_diffeomorph x₀ γ
    set A := (E.symm.trans D).trans E
    have hAapp : ∀ z : ℂ, A z = E (pathCoverDeck x₀ γ (E.symm z)) := by
      intro z
      have h1 : A z = E (D (E.symm z)) := rfl
      rw [h1, hD]
    have hAsm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (⇑A) := A.contMDiff
    have hAdiff : Differentiable ℂ (⇑A) := hAsm.contDiff.differentiable (by simp)
    have hAinj : Function.Injective (⇑A) := A.toEquiv.injective
    obtain ⟨a, c, ha0, hAeq⟩ := eq_affine_of_differentiable_of_injective hAdiff hAinj
    have ha1 : a = 1 := by
      by_cases hfix : ∃ z : ℂ, A z = z
      · obtain ⟨z, hz⟩ := hfix
        have h2 : pathCoverDeck x₀ γ (E.symm z) = E.symm z := by
          apply E.toEquiv.injective
          change E (pathCoverDeck x₀ γ (E.symm z)) = E (E.symm z)
          rw [← hAapp z, hz, E.apply_symm_apply]
        have hid := pathCoverDeck_id_of_fixed x₀ γ h2
        have hAid : ∀ v : ℂ, A v = v := by
          intro v
          rw [hAapp v, hid (E.symm v), E.apply_symm_apply]
        have e0 : a * 0 + c = 0 := (congrFun hAeq.symm 0).trans (hAid 0)
        have e1 : a * 1 + c = 1 := (congrFun hAeq.symm 1).trans (hAid 1)
        linear_combination e1 - e0
      · push Not at hfix
        refine affine_isTranslation_of_fixedPointFree (a := a) (b := c) ?_
        intro z heq
        exact hfix z ((congrFun hAeq z).trans heq)
    refine ⟨c, fun pc => ?_⟩
    have h4 : A (E pc) = a * E pc + c := by rw [hAeq]
    have h3 : A (E pc) = E (pathCoverDeck x₀ γ pc) := by
      rw [hAapp (E pc), E.symm_apply_apply]
    rw [← h3, h4, ha1, one_mul]
  choose ψ hψ using hex
  -- Additivity of the translation constants.
  have hadd : ∀ γ δ : Path.Homotopic.Quotient x₀ x₀, ψ (γ.trans δ) = ψ γ + ψ δ := by
    intro γ δ
    have hcomp : pathCoverDeck x₀ γ (pathCoverDeck x₀ δ (pathCoverBase x₀))
        = pathCoverDeck x₀ (γ.trans δ) (pathCoverBase x₀) :=
      congrArg (PathCover.mk (pathCoverBase x₀).pt)
        (Path.Homotopic.Quotient.trans_assoc γ δ (pathCoverBase x₀).cls).symm
    have h2 : E (pathCoverDeck x₀ γ (pathCoverDeck x₀ δ (pathCoverBase x₀)))
        = E (pathCoverBase x₀) + ψ δ + ψ γ := by
      rw [hψ γ (pathCoverDeck x₀ δ (pathCoverBase x₀)), hψ δ (pathCoverBase x₀)]
    rw [hcomp, hψ (γ.trans δ) (pathCoverBase x₀)] at h2
    have h3 : ψ (γ.trans δ) = ψ δ + ψ γ := by
      rw [add_assoc] at h2
      exact add_left_cancel h2
    rw [h3, add_comm]
  -- Injectivity of the translation constants.
  have hinj : Function.Injective ψ := by
    intro γ δ h
    have h1 : E (pathCoverDeck x₀ γ (pathCoverBase x₀))
        = E (pathCoverDeck x₀ δ (pathCoverBase x₀)) := by
      rw [hψ γ (pathCoverBase x₀), hψ δ (pathCoverBase x₀), h]
    have h2 : pathCoverDeck x₀ γ (pathCoverBase x₀)
        = pathCoverDeck x₀ δ (pathCoverBase x₀) := E.toEquiv.injective h1
    have h' : (⟨x₀, γ.trans (⟦Path.refl x₀⟧ : Path.Homotopic.Quotient x₀ x₀)⟩ :
          PathCover x₀)
        = ⟨x₀, δ.trans (⟦Path.refl x₀⟧ : Path.Homotopic.Quotient x₀ x₀)⟩ := h2
    rw [PathCover.mk.injEq] at h'
    have h3 : γ.trans (Path.Homotopic.Quotient.refl x₀)
        = δ.trans (Path.Homotopic.Quotient.refl x₀) := eq_of_heq h'.2
    calc γ = γ.trans (Path.Homotopic.Quotient.refl x₀) :=
          (Path.Homotopic.Quotient.trans_refl γ).symm
      _ = δ.trans (Path.Homotopic.Quotient.refl x₀) := h3
      _ = δ := Path.Homotopic.Quotient.trans_refl δ
  exact ⟨ψ, hadd, hinj, fun γ pc => hψ γ pc⟩

/-- **Discreteness of the deck translations**: the translation constants are the fiber over
the basepoint transported through the homeomorphism and a translation, and fibers of a
covering map are discrete. -/
theorem discreteTopology_deck_translations {N : Type*} [TopologicalSpace N]
    [ChartedSpace ℂ N] [T2Space N] [ConnectedSpace N] (x₀ : N)
    (E : PathCover x₀ ≃ₜ ℂ) (ψ : Path.Homotopic.Quotient x₀ x₀ → ℂ)
    (hdeck : ∀ (γ : Path.Homotopic.Quotient x₀ x₀) (pc : PathCover x₀),
      E (pathCoverDeck x₀ γ pc) = E pc + ψ γ) :
    DiscreteTopology ↥(Set.range ψ) := by
  classical
  have hfib : DiscreteTopology ↥(pathCoverProj x₀ ⁻¹' {x₀}) :=
    (pathCoverProj_isCoveringMap x₀ x₀).1
  have hmem : ∀ τ : ↥(Set.range ψ),
      E.symm ((τ : ℂ) + E (pathCoverBase x₀)) ∈ pathCoverProj x₀ ⁻¹' {x₀} := by
    rintro ⟨τ, γ, rfl⟩
    have h1 : ψ γ + E (pathCoverBase x₀) = E (pathCoverDeck x₀ γ (pathCoverBase x₀)) := by
      rw [hdeck γ (pathCoverBase x₀), add_comm]
    change E.symm (ψ γ + E (pathCoverBase x₀)) ∈ pathCoverProj x₀ ⁻¹' {x₀}
    rw [Set.mem_preimage, Set.mem_singleton_iff, h1, E.symm_apply_apply,
      pathCoverProj_deck]
    rfl
  have hcont : Continuous fun τ : ↥(Set.range ψ) =>
      (⟨E.symm ((τ : ℂ) + E (pathCoverBase x₀)), hmem τ⟩ :
        ↥(pathCoverProj x₀ ⁻¹' {x₀})) := by
    refine Continuous.subtype_mk ?_ _
    exact E.symm.continuous.comp (continuous_subtype_val.add continuous_const)
  have hinj : Function.Injective fun τ : ↥(Set.range ψ) =>
      (⟨E.symm ((τ : ℂ) + E (pathCoverBase x₀)), hmem τ⟩ :
        ↥(pathCoverProj x₀ ⁻¹' {x₀})) := by
    intro τ τ₂ h
    have h1 : E.symm ((τ : ℂ) + E (pathCoverBase x₀))
        = E.symm ((τ₂ : ℂ) + E (pathCoverBase x₀)) := congrArg Subtype.val h
    have h2 := E.symm.injective h1
    exact Subtype.ext (add_right_cancel h2)
  exact DiscreteTopology.of_continuous_injective hcont hinj

end RiemannDynamics
