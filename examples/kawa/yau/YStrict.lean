module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-! # Stability of a strict local maximum under uniform convergence -/

public section
namespace KAWA.Yau
open Filter Set
open scoped Topology

/-- Maximize each approximant on a fixed closed neighbourhood.
The strict gap on each compact outer region forces these maximizers
to converge, so they are eventually local maxima in the ambient space. -/
theorem strict_max_limit {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) (u : ℕ → X → ℝ) (f : X → ℝ)
    (hc : ∀ i, Continuous (u i)) (hf : Continuous f)
    (ht : TendstoUniformly u f atTop) (hmax : ∀ᶠ y in 𝓝[≠] x, f y < f x) :
    ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧ ∀ᶠ i in atTop, IsLocalMax (u i) (v i) := by
  have hh : {y | y ≠ x → f y < f x} ∈ 𝓝 x := eventually_nhdsWithin_iff.mp hmax
  obtain ⟨K,hK,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset hh
  have hx := mem_of_mem_nhds hK
  have h (i : ℕ) := hclosed.isCompact.exists_isMaxOn ⟨x,hx⟩ (hc i).continuousOn
  choose v hv hmv using h
  have hvx : Tendsto v atTop (𝓝 x) := by
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨W,hWU,hW,hxW⟩ := mem_nhds_iff.mp hU
    by_cases ho : (K \ W).Nonempty
    · obtain ⟨y,hy,hm⟩ :=
        (show IsClosed (K \ W) from hclosed.inter hW.isClosed_compl).isCompact.exists_isMaxOn ho hf.continuousOn
      have hgap : f y < f x := hsub hy.1 (fun he ↦ hy.2 (he.symm ▸ hxW))
      have hpos : 0 < (f x - f y) / 2 := half_pos (sub_pos.mpr hgap)
      filter_upwards [Metric.tendstoUniformly_iff.mp ht _ hpos] with i hi
      apply hWU
      by_contra hne
      have hfy : f (v i) ≤ f y := hm ⟨hv i,hne⟩
      have hux : u i x ≤ u i (v i) := hmv i hx
      have h₁ := hi x
      have h₂ := hi (v i)
      rw [Real.dist_eq,abs_lt] at h₁ h₂
      linarith only [h₁,h₂,hfy,hux]
    · exact Eventually.of_forall fun i ↦
        hWU (by by_contra hne; exact ho ⟨v i,hv i,hne⟩)
  refine ⟨v,hvx,?_⟩
  filter_upwards [hvx.eventually (eventually_mem_nhds_iff.mpr hK)] with i hi
  exact (hmv i).isLocalMax hi

end KAWA.Yau
