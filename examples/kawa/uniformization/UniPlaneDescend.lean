import UniPlaneCover
import UniModel

/-! # Analytic descent from a path cover

A map out of the path cover having the same fibers as its projection
descends to a bijection as soon as it has local sections everywhere.
Holomorphy in each direction follows by composing with local sections.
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
  [ConnectedSpace M]

theorem descend_analytic (x₀ : M) {Q : Type*} [TopologicalSpace Q] [ChartedSpace V Q]
    (q : PathCover x₀ → Q) (hq : ContMDiff C J ω q)
    (hf : ∀ a b, q a = q b ↔ pathCoverProj x₀ a = pathCoverProj x₀ b)
    (hs : ∀ y : Q, ∃ s : Q → PathCover x₀, ContMDiffAt J C ω s y ∧
      ∀ᶠ z in 𝓝 y, q (s z) = z) :
    ∃ f : Diffeomorph C J M Q ω, ∀ a, f (pathCoverProj x₀ a) = q a := by
  classical
  choose t ht using (isQuotientMap_pathCoverProj x₀).surjective
  let g := q ∘ t
  have hc (a : PathCover x₀) : g (pathCoverProj x₀ a) = q a :=
    (hf _ _).mpr (ht _)
  have hi : Function.Injective g := by
    intro x y h
    exact (ht x).symm.trans (((hf _ _).mp h).trans (ht y))
  have hu : Function.Surjective g := by
    intro y
    obtain ⟨s,_,he⟩ := hs y
    exact ⟨pathCoverProj x₀ (s y),(hc _).trans he.self_of_nhds⟩
  let f := Equiv.ofBijective g ⟨hi,hu⟩
  have hd : ContMDiff C J ω f := by
    intro x
    obtain ⟨s,hd,he⟩ := pathCover_local_section x₀ x
    apply ((hq _).comp x hd).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    exact (congrArg g hz.symm).trans (hc _)
  have hd' : ContMDiff J C ω f.symm := by
    intro y
    obtain ⟨s,hd,he⟩ := hs y
    apply ((pathCoverProj_smooth x₀ _).comp y hd).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    exact f.injective ((f.apply_symm_apply z).trans ((hc (s z)).trans hz).symm)
  exact ⟨⟨f,hd,hd'⟩,hc⟩

end KAWA.Uni
