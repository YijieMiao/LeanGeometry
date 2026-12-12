module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Openness of chartwise positivity on a compact space

In each chart a linear map assigns a continuous function on the chart
times a compact space of test vectors. The functions may vary with the
choice of chart. Only strict positivity in all directions must agree
on overlaps.
-/

public section

namespace KAWA

open Set

private theorem isOpen_forall_compact {Y S : Type*} [TopologicalSpace Y]
    [TopologicalSpace S] [CompactSpace S] {W : Set (Y × S)} (hW : IsOpen W) :
    IsOpen {y : Y | ∀ s : S, (y, s) ∈ W} := by
  refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ?_
  have hs : ({y} : Set Y) ×ˢ (univ : Set S) ⊆ W := by
    rintro ⟨a, b⟩ ⟨ha, -⟩
    obtain rfl : a = y := ha
    exact hy b
  obtain ⟨U, V, hU, _, hyU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hs
  exact ⟨U, fun _ ha s ↦ hUV ⟨ha, hV (mem_univ s)⟩, hU, hyU (mem_singleton y)⟩

/-- Positivity of a linear family in all directions is open in the real
module topology. The chart cover can be infinite. A compact Hausdorff
base automatically provides the local compactness instance. -/
theorem isOpen_positive_of_cover {E X S ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E]
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    [TopologicalSpace S] [CompactSpace S]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (L : ∀ i, E →ₗ[ℝ] C(↥(U i) × S, ℝ))
    (hag : ∀ e i j x (hi : x ∈ U i) (hj : x ∈ U j),
      (∀ v : S, 0 < L i e (⟨x, hi⟩, v)) ↔ (∀ v : S, 0 < L j e (⟨x, hj⟩, v))) :
    IsOpen {e : E | ∀ i x, 0 < L i e x} := by
  let P := fun i ↦ {p : E × ↥(U i) | ∀ v : S, 0 < L i p.1 (p.2, v)}
  have hp (i : ι) : IsOpen (P i) := by
    let := (hU i).locallyCompactSpace
    let F := fun p : (E × ↥(U i)) × S ↦ L i p.1.1 (p.1.2, p.2)
    have hf : Continuous F :=
      ((IsModuleTopology.continuous_of_linearMap (L i)).comp continuous_fst.fst).eval
        (continuous_fst.snd.prodMk continuous_snd)
    exact isOpen_forall_compact (isOpen_lt continuous_const hf)
  let W : Set (E × X) := ⋃ i, Prod.map id Subtype.val '' P i
  have hw : IsOpen W := isOpen_iUnion fun i ↦
    (IsOpenMap.id.prodMap (hU i).isOpenMap_subtype_val) _ (hp i)
  have he : {e : E | ∀ i x, 0 < L i e x} = {e : E | ∀ x : X, (e, x) ∈ W} := by
    ext e
    constructor
    · intro he x
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i, (e, ⟨x, hi⟩), fun v ↦ he i (⟨x, hi⟩, v), rfl⟩
    · rintro he i ⟨⟨x, hi⟩, v⟩
      obtain ⟨j, ⟨a, ⟨y, hj⟩⟩, ha, h⟩ := mem_iUnion.mp (he x)
      change (a, y) = (e, x) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (hag a j i y hj hi).mp ha v
  rw [he]
  exact isOpen_forall_compact hw

end KAWA
