module

public import SectionExtinction
public import LeanGeometry.Geometry.Metric.GromovHausdorff

/-! # The two-map definition of convergence in §2.6 at a finite final time -/

public section
namespace KAWA
open Set Filter Metric GromovHausdorff
open scoped Topology

theorem ghClose_point_iff (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (ε : Ioi (0 : ℝ)) :
    GHClose X Unit ε ↔ diam (univ : Set X) ≤ ε.val := by
  constructor
  · rintro ⟨F,_,hd,_⟩
    refine diam_le_of_forall_dist_le ε.property.le fun x _ y _ ↦ ?_
    simpa only [Subsingleton.elim (F y) (F x),dist_self,sub_zero,abs_dist] using hd x y
  · intro h
    refine ghClose_of_surjective (fun _ : X ↦ ()) (fun _ ↦ ⟨Classical.arbitrary X,rfl⟩) ?_
    intro x y
    rw [dist_self,sub_zero,abs_dist]
    exact (dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ x) (mem_univ y)).trans h

/-- Taking the left limit at the terminal time, formula (4.7) agrees
with the tolerance definition in the notes and with Mathlib convergence. -/
theorem extinction_at_terminal (T : ℝ) (X : ℝ → Type*)
    [∀ t, MetricSpace (X t)] [∀ t, CompactSpace (X t)] [∀ t, Nonempty (X t)] :
    let D := fun t ↦ diam (univ : Set (X t))
    (Tendsto D (𝓝[<] T) (𝓝 0) ↔
      ∀ ε : Ioi (0 : ℝ), ∀ᶠ t in 𝓝[<] T, GHClose (X t) Unit ε) ∧
    (Tendsto D (𝓝[<] T) (𝓝 0) ↔
      Tendsto (fun t ↦ toGHSpace (X t)) (𝓝[<] T) (𝓝 (toGHSpace Unit))) := by
  intro D
  refine ⟨?_,extinction_iff_GH _ X⟩
  simp only [ghClose_point_iff]
  constructor
  · intro h ε
    exact (h.eventually (gt_mem_nhds ε.property)).mono (fun _ ht ↦ le_of_lt ht)
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hd,hl⟩ := exists_between hε
    filter_upwards [h ⟨δ,hd⟩] with t ht
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ D t from diam_nonneg)]
    exact lt_of_le_of_lt ht hl

end KAWA
