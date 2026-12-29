module

public import RRegular
import RSubcover

/-!
# A countable Borel partition of the regular part

Refine the open ambient neighborhoods first. Pull each Borel piece back to
its parameter domain so that overlaps are removed in the ambient space.
-/

public section
noncomputable section
namespace KAWA.CT
open Set MeasureTheory TopologicalSpace DifferentialGeometry

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- In a second-countable ambient space the regular part admits a countable
partition by parametrizations restricted to Borel sets in Euclidean space. -/
theorem exists_regular_partition (m : ℕ) (V : Set X) [SecondCountableTopology X] :
    ∃ (I : Set (RegularPatch (n := n) m V)) (_ : I.Countable)
      (s : ↥I → Set (EuclideanSpace ℂ (Fin m))),
      PartitionsRegular (fun i : ↥I ↦ i.val) s := by
  classical
  obtain ⟨I, hI, S, hS, hsub, hdis, hcov⟩ := disjoint_open_cover
    (fun p : RegularPatch (n := n) m V ↦ p.W) (fun p ↦ p.open_W)
  let e := euclideanModelEquiv m
  let D := fun i : ↥I ↦ e.symm ⁻¹' i.val.U
  let G := fun i : ↥I ↦ i.val.g ∘ e.symm
  let s := fun i : ↥I ↦ D i ∩ G i ⁻¹' S i
  have him (i : ↥I) : G i '' s i = V ∩ S i := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(patch_mem i.val hz.1).1.1, hz.2⟩
    · rintro ⟨hx, hxS⟩
      have hmem : x ∈ i.val.g '' i.val.U := by
        rw [i.val.image]
        exact ⟨hx, hsub i hxS⟩
      obtain ⟨z, hz, rfl⟩ := hmem
      have hg : G i (e z) = i.val.g z := by simp only [G, Function.comp_apply, e.symm_apply_apply]
      refine ⟨e z, ⟨?_, ?_⟩, hg⟩
      · change e.symm (e z) ∈ i.val.U
        rwa [e.symm_apply_apply]
      · change G i (e z) ∈ S i
        rwa [hg]
  refine ⟨I, hI, s, ?_, fun _ _ hz ↦ hz.1, ?_, ?_⟩
  · intro i
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    let : MeasurableSpace (EuclideanSpace ℂ (Fin m)) := borel _
    have : BorelSpace (EuclideanSpace ℂ (Fin m)) := ⟨rfl⟩
    have hd : MeasurableSet (D i) := (i.val.open_U.preimage e.symm.continuous).measurableSet
    have hc : ContinuousOn (G i) (D i) := fun z hz ↦
      ((i.val.hol _ hz).continuousAt.comp e.symm.continuous.continuousAt).continuousWithinAt
    have hm : Measurable ((D i).piecewise (G i) (fun _ ↦ G i 0)) :=
      hc.measurable_piecewise continuousOn_const hd
    have he : s i = D i ∩ ((D i).piecewise (G i) (fun _ ↦ G i 0)) ⁻¹' S i := by
      ext z
      by_cases hz : z ∈ D i
      · simp only [s, mem_inter_iff, mem_preimage, piecewise_eq_of_mem _ _ _ hz]
      · simp only [s, mem_inter_iff, hz, false_and]
    rw [he]
    exact hd.inter (hm (hS i))
  · intro i j hij
    change Disjoint (G i '' s i) (G j '' s j)
    rw [him, him]
    exact (hdis hij).mono inter_subset_right inter_subset_right
  · change (⋃ i, G i '' s i) = V ∩ ⋃ p : RegularPatch (n := n) m V, p.W
    simp only [him, ← inter_iUnion, hcov]

end KAWA.CT
