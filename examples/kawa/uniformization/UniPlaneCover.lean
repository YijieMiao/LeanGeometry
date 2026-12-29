import UniPlaneDeck

/-! # Analytic local sections of the path cover

The projection becomes the identity in suitable charts. These same
charts produce local holomorphic sections at every point downstairs.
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

theorem pathCoverProj_smooth (x₀ : M) : ContMDiff C C ω (pathCoverProj x₀) := by
  intro pc
  obtain ⟨e,he,f,hf,hx,_,hm,hc⟩ := exists_charts_pathCoverProj_comm x₀ pc
  have ht : e pc ∈ f.target := by
    rw [← hc pc hx]
    exact f.map_source (hm pc hx)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hf ht).comp pc
    (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with qc hq
  rw [Function.comp_apply,← hc qc hq,f.left_inv (hm qc hq)]

theorem pathCover_local_section [ConnectedSpace M] (x₀ y : M) :
    ∃ s : M → PathCover x₀, ContMDiffAt C C ω s y ∧
      ∀ᶠ z in 𝓝 y, pathCoverProj x₀ (s z) = z := by
  obtain ⟨pc,rfl⟩ := (isQuotientMap_pathCoverProj x₀).surjective y
  obtain ⟨e,he,f,hf,hx,hy,hm,hc⟩ := exists_charts_pathCoverProj_comm x₀ pc
  have ht : f (pathCoverProj x₀ pc) ∈ e.target := by
    rw [hc pc hx]
    exact e.map_source hx
  refine ⟨e.symm ∘ f,(contMDiffAt_symm_of_mem_maximalAtlas he ht).comp _
    (contMDiffAt_of_mem_maximalAtlas hf hy),?_⟩
  filter_upwards [f.open_source.mem_nhds hy,
    (f.continuousAt hy).eventually (e.open_target.mem_nhds ht)] with z hz hz'
  apply f.injOn (hm _ (e.map_target hz')) hz
  rw [hc _ (e.map_target hz'),e.right_inv hz']

end KAWA.Uni
