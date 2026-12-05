module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! # A Lipschitz retraction onto a finite union of coordinate orthants

In the supremum metric, subtract the distance to the union from every
coordinate and take the positive part. Every surviving coordinate belongs to
the support of a nearest point. Thus the result lies in a single permitted
orthant, and points of the union are fixed.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Metric
open scoped NNReal

variable {V : Type*} [Fintype V]

/-- The cone on a finite geometric realization in barycentric coordinates.
A vector belongs if it is nonnegative and supported inside an allowed face. -/
@[expose] def simplicialCone (faces : Set (Finset V)) : Set (V → ℝ) :=
  {x | ∃ s ∈ faces, (∀ i, 0 ≤ x i) ∧ ∀ i ∉ s, x i = 0}

theorem isClosed_simplicialCone (faces : Set (Finset V)) : IsClosed (simplicialCone faces) := by
  classical
  let face (s : Finset V) := {x : V → ℝ | (∀ i, 0 ≤ x i) ∧ ∀ i ∉ s, x i = 0}
  have heq : simplicialCone faces = ⋃ s : faces, face s.1 := by
    ext x
    simp [simplicialCone, face]
    grind
  rw [heq]
  apply isClosed_iUnion_of_finite
  intro s
  have hnn : IsClosed {x : V → ℝ | ∀ i, 0 ≤ x i} := by
    simpa only [ofPred_forall] using (isClosed_iInter (f := fun i : V => {x : V → ℝ | 0 ≤ x i})
      (fun i => isClosed_le continuous_const (continuous_apply i)))
  have hzero : IsClosed {x : V → ℝ | ∀ i ∉ s.val, x i = 0} := by
    have := isClosed_iInter (f := fun i : V => ⋂ (_ : i ∉ s.val), {x : V → ℝ | x i = 0})
      (fun i => isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const))
    simpa only [ofPred_forall] using this
  exact hnn.inter hzero

/-- A 2-Lipschitz global retraction in the supremum metric in arbitrary finite
dimension. The family may list only maximal faces. -/
theorem simplicialCone_lipschitz_retraction (faces : Set (Finset V)) (hne : faces.Nonempty) :
    ∃ r : (V → ℝ) → (V → ℝ), LipschitzWith 2 r ∧
      (∀ x, r x ∈ simplicialCone faces) ∧ ∀ x ∈ simplicialCone faces, r x = x := by
  let C := simplicialCone faces
  let r (x : V → ℝ) (i : V) := max (x i - infDist x C) 0
  have hC : C.Nonempty := by
    obtain ⟨s,hs⟩ := hne
    exact ⟨0, s, hs, fun _ => le_rfl, fun _ _ => rfl⟩
  refine ⟨r,fun x y => edist_pi_le_iff.mpr (fun i => ?_),fun x => ?_,fun x hx => ?_⟩
  · have e := (LipschitzWith.eval (α := fun _ : V => ℝ) i).sub (lipschitz_infDist_pt C)
    have p := e.max_const 0
    simpa [r,Function.comp_def,one_add_one_eq_two] using p x y
  · obtain ⟨y,⟨s,hs,hy,hy'⟩,hd⟩ := (isClosed_simplicialCone faces).exists_infDist_eq_dist hC x
    refine ⟨s,hs,fun i => le_max_right _ _,fun i hi => max_eq_right ?_⟩
    have h := dist_le_pi_dist x y i
    rw [Real.dist_eq,hy' i hi,sub_zero,← hd] at h
    exact sub_nonpos.mpr ((le_abs_self _).trans h)
  · funext i
    obtain ⟨s,hs,hn,_⟩ := hx
    have hz : infDist x C = 0 := infDist_zero_of_mem ⟨s,hs,hn,by assumption⟩
    simp [r,hz,hn i]

end BoundaryMinimizers
