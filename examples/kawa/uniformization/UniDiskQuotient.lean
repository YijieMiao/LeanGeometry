import UniDiscGroup
import UniDiscLift
import UniPlaneDescend

/-! # An analytic disk quotient, with an explicit orbit identification -/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics KAWA.Disc
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- The action on the disk is the conjugate of precomposition by loops.
The resulting biholomorphism intertwines the two projections. -/
theorem disk_quotient (x : X)
    (E : letI := scalarCharted X
         Diffeomorph C C (PathCover x) ↥unitOpenDisk ω) :
    let Γ := (FundamentalGroup X x)ᵐᵒᵖ
    letI := scalarCharted X
    letI := scalarManifold X
    letI := diskAction x E
    letI := diskAction_free x E
    letI := diskAction_proper x E
    letI := continuous_action Γ (diskAction_analytic x E)
    letI := manifold Γ (diskAction_analytic x E)
    CompactSpace (Surface Γ) ∧
      ∃ f : Diffeomorph J J X (Surface Γ) ω, ∀ a : PathCover x,
        f (pathCoverProj x a) = Quotient.mk (MulAction.orbitRel Γ Domain) (E a) := by
  let Γ := (FundamentalGroup X x)ᵐᵒᵖ
  let := scalarCharted X
  let := scalarManifold X
  let := diskAction x E
  let := diskAction_free x E
  let := diskAction_proper x E
  let := continuous_action Γ (diskAction_analytic x E)
  let := manifold Γ (diskAction_analytic x E)
  let q : PathCover x → Surface Γ := fun a ↦ Quotient.mk (MulAction.orbitRel Γ Domain) (E a)
  have hq : ContMDiff C J ω q := (disk_mk Γ).comp E.contMDiff
  have hf : ∀ a b, q a = q b ↔ pathCoverProj x a = pathCoverProj x b := by
    intro a b
    change Quotient.mk (MulAction.orbitRel Γ Domain) (E a) =
      Quotient.mk (MulAction.orbitRel Γ Domain) (E b) ↔ _
    rw [Quotient.eq, MulAction.orbitRel_apply]
    have hh := diskAction_fibers x E (E b) (E a)
    rw [E.symm_apply_apply,E.symm_apply_apply] at hh
    exact hh.symm.trans eq_comm
  have hs : ∀ y : Surface Γ, ∃ s : Surface Γ → PathCover x,
      ContMDiffAt J C ω s y ∧ ∀ᶠ z in 𝓝 y, q (s z) = z := by
    intro y
    obtain ⟨s,h,h'⟩ := disk_section Γ y
    refine ⟨E.symm ∘ s,(E.symm.contMDiff _).comp y h,?_⟩
    filter_upwards [h'] with z hz
    simpa only [q, Function.comp_apply,E.apply_symm_apply] using hz
  obtain ⟨g,hg⟩ := descend_analytic x q hq hf hs
  exact ⟨g.toHomeomorph.compactSpace,(scalarEquiv X).trans g,hg⟩

end KAWA.Uni
