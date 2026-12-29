module

public import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Tactic.Linarith

/-! # Diameter and convergence to a point, Tosatti §4.5, p. 37 -/

public section
noncomputable section
namespace KAWA
open GromovHausdorff Metric Set Filter
open scoped Topology

/-- The exact distance, including singleton source spaces. -/
theorem ghDist_point (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    dist (toGHSpace X) (toGHSpace Unit) = diam (Set.univ : Set X) / 2 := by
  change ghDist X Unit = _
  refine le_antisymm ?_ ?_
  · have h := ghDist_le_of_approx_subsets (s := Set.univ (α := X)) (fun _ ↦ ())
      (ε₁ := 0) (ε₂ := diam (Set.univ : Set X)) (ε₃ := 0)
      (fun x ↦ ⟨x,mem_univ _,by simp⟩)
      (fun y ↦ ⟨⟨Classical.arbitrary X,mem_univ _⟩,by simp⟩) (by
        intro x y
        rw [dist_self,sub_zero,abs_of_nonneg dist_nonneg]
        exact dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ (x : X)) (mem_univ (y : X)))
    simpa only [zero_add,add_zero] using h
  obtain ⟨f,g,hf,_,he⟩ := ghDist_eq_hausdorffDist X Unit
  rw [he,show range g = {g ()} by
    ext x
    exact ⟨by rintro ⟨⟨⟩,rfl⟩; rfl, fun h ↦ ⟨(),(mem_singleton_iff.mp h).symm⟩⟩]
  have hf' := (isCompact_range hf.continuous).isBounded
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f)
    (singleton_nonempty (g ())) hf' (isCompact_singleton.isBounded)
  have hd (x : X) : dist (f x) (g ()) ≤ hausdorffDist (range f) {g ()} := by
    rw [← infDist_singleton]
    exact infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
  rw [div_le_iff₀ zero_lt_two]
  refine diam_le_of_forall_dist_le_of_nonempty univ_nonempty fun x _ y _ ↦ ?_
  rw [← hf.dist_eq x y]
  linarith [dist_triangle_right (f x) (f y) (g ()),hd x,hd y]

/-- The equivalence holds along any filter, in particular the left filter at
the maximal time, for arbitrary varying compact nonempty metric spaces. -/
theorem extinction_iff_GH {ι : Type*} (l : Filter ι) (X : ι → Type*)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] :
    Tendsto (fun i ↦ diam (Set.univ : Set (X i))) l (𝓝 0) ↔
      Tendsto (fun i ↦ toGHSpace (X i)) l (𝓝 (toGHSpace Unit)) := by
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  simp only [ghDist_point]
  constructor
  · intro h
    simpa only [zero_div] using h.div_const 2
  · intro h
    simpa only [div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),zero_mul] using h.mul_const 2

end KAWA
