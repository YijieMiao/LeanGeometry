import UniPlaneDescend
import UniPlanePeriods
import TorusAtlas

/-! # The planar branch of compact curve uniformization

The faithful translation representation on the plane yields a discrete
additive subgroup. Its quotient, in the atlas of Example 3.13, is
biholomorphic to the given curve. In particular the quotient is compact.
-/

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

section Quotient

variable (Λ : AddSubgroup ℂ) [DiscreteTopology Λ]

theorem torus_projection_smooth :
    ContMDiff C J ω (QuotientAddGroup.mk : ℂ → ℂ ⧸ Λ) := by
  intro x
  let e := (Torus.projection_local Λ).localInverseAt (scalar.symm x)
  have he : e ∈ atlas V (ℂ ⧸ Λ) := (Torus.projection_local Λ).localInverseAt_symm _
  have hx : scalar.symm x ∈ e.target :=
    (Torus.projection_local Λ).self_mem_localInverseAt_target
  have ht := contMDiffAt_symm_of_mem_maximalAtlas
    (subset_maximalAtlas (I := J) (n := ω) he) hx
  rw [show ⇑e.symm = Torus.projection Λ from (Torus.projection_local Λ).localInverseAt_symm _]
    at ht
  exact ht.comp x (contMDiffAt_iff_contDiffAt.mpr
    scalar.symm.toContinuousLinearMap.contDiff.contDiffAt)

theorem torus_local_section (y : ℂ ⧸ Λ) :
    ∃ s : (ℂ ⧸ Λ) → ℂ, ContMDiffAt J C ω s y ∧
      ∀ᶠ z in 𝓝 y, (QuotientAddGroup.mk (s z) : ℂ ⧸ Λ) = z := by
  let e := achart V y
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hd := contMDiffAt_of_mem_maximalAtlas
    (subset_maximalAtlas (I := J) (n := ω) e.property) hy
  refine ⟨scalar ∘ e.val,(contMDiffAt_iff_contDiffAt.mpr
    scalar.toContinuousLinearMap.contDiff.contDiffAt).comp y hd,?_⟩
  filter_upwards [e.val.open_source.mem_nhds hy] with z hz
  change Torus.projection Λ (e.val z) = z
  rw [← Torus.chart_symm Λ e,e.val.left_inv hz]

end Quotient

section Scalar

variable [T2Space M] [ConnectedSpace M] (x₀ : M)
  (E : Diffeomorph C C (PathCover x₀) ℂ ω)

/-- Biholomorphic descent with exact compatibility of projections. -/
theorem plane_torus_comm :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
      ∃ f : Diffeomorph C J M (ℂ ⧸ Λ) ω,
        ∀ a, f (pathCoverProj x₀ a) = QuotientAddGroup.mk (E a) := by
  obtain ⟨Λ,hΛ,hf⟩ := deck_quotient_fibers x₀ E
  refine ⟨Λ,hΛ,?_⟩
  refine descend_analytic x₀ (QuotientAddGroup.mk ∘ E)
    ((torus_projection_smooth Λ).comp E.contMDiff) hf ?_
  intro y
  obtain ⟨s,hd,hs⟩ := torus_local_section Λ y
  refine ⟨E.symm ∘ s,(E.symm.contMDiff _).comp y hd,?_⟩
  filter_upwards [hs] with z hz
  rw [Function.comp_apply,Function.comp_apply,E.apply_symm_apply,hz]

include E in
theorem plane_torus [CompactSpace M] :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
      CompactSpace (ℂ ⧸ Λ) ∧ Nonempty (Diffeomorph C J M (ℂ ⧸ Λ) ω) := by
  obtain ⟨Λ,hd,f,_⟩ := plane_torus_comm x₀ E
  exact ⟨Λ,hd,Function.Surjective.compactSpace f.continuous f.surjective,⟨f⟩⟩

end Scalar

section Vector

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold J ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X]

/-- A compact curve with planar universal cover has a discrete cocompact
period group and a biholomorphism to the model torus in singleton coordinates. -/
theorem plane_torus_vector (x₀ : X)
    (E : letI := scalarCharted X
         Diffeomorph C C (PathCover x₀) ℂ ω) :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ,
      CompactSpace (ℂ ⧸ Λ) ∧ Nonempty (Diffeomorph J J X (ℂ ⧸ Λ) ω) := by
  let := scalarCharted X
  let : IsManifold C ω X := scalarManifold X
  obtain ⟨Λ,hd,hc,⟨f⟩⟩ := plane_torus x₀ E
  exact ⟨Λ,hd,hc,⟨(scalarEquiv X).trans f⟩⟩

end Vector
end KAWA.Uni
