module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Countable disjoint Borel refinement of an open family
-/

public section
namespace KAWA.CT

open Set TopologicalSpace

/-- Select a countable subfamily with the same union, then assign each point
to the first selected open set containing it. The indexing set may be empty. -/
theorem disjoint_open_cover {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {ι : Type*} (W : ι → Set X) (ho : ∀ i, IsOpen (W i)) :
    ∃ (I : Set ι) (_ : I.Countable) (S : ↥I → Set X),
      (∀ i, @MeasurableSet X (borel X) (S i)) ∧ (∀ i, S i ⊆ W i.val) ∧
      Pairwise (Function.onFun Disjoint S) ∧ (⋃ i, S i) = ⋃ i, W i := by
  classical
  obtain ⟨I, hI, hcov⟩ := isOpen_iUnion_countable W ho
  obtain ⟨code, hcode⟩ := Set.countable_iff_exists_injective.mp hI
  let earlier (i : ↥I) := ⋃ j : ↥I, ⋃ (_ : code j < code i), W j.val
  let S (i : ↥I) := W i.val \ earlier i
  have dis (i j : ↥I) (hij : code i < code j) : Disjoint (S i) (S j) := by
    refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
    exact hj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, hi.1⟩⟩)
  refine ⟨I, hI, S, ?_, fun _ ↦ sdiff_subset, ?_, ?_⟩
  · intro i
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have he : IsOpen (earlier i) := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j.val
    exact (ho i.val).measurableSet.diff he.measurableSet
  · intro i j hij
    exact (lt_or_gt_of_ne (hcode.ne hij)).elim (dis i j) (fun h ↦ (dis j i h).symm)
  · apply Set.Subset.antisymm
    · exact iUnion_subset fun i ↦ sdiff_subset.trans (subset_iUnion _ i.val)
    · intro x hx
      rw [← hcov] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
      let P (k : ℕ) := ∃ j : ↥I, code j = k ∧ x ∈ W j.val
      have hex : ∃ k, P k := ⟨_, ⟨i, hiI⟩, rfl, hxi⟩
      obtain ⟨j, hj, hxj⟩ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨j, hxj, ?_⟩
      intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      obtain ⟨hlt, hxk⟩ := mem_iUnion.mp hk
      exact (Nat.find_min hex (hlt.trans_eq hj)) ⟨k, rfl, hxk⟩

end KAWA.CT
