module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Recovering the next spatial jet after prolongation

The last slot can be uncurried isometrically. Projecting the pair onto
its derivative component has operator norm at most one, so there is
no loss of constants at this step.
-/

public section
namespace KAWA
open Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every derivative order of the prolonged field bounds the next
derivative order of the original field, pointwise on the open set. -/
theorem norm_iteratedFDeriv_succ_le_pair {f : E → F} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ≤
      ‖iteratedFDeriv ℝ j (fun z ↦ (f z, fderiv ℝ f z)) x‖ := by
  have h := hU.contDiffOn_iff.mp hf hx
  have hv := h.prodMk (h.fderiv_right (m := ∞) (by simp))
  let L := ContinuousLinearMap.snd ℝ F (E →L[ℝ] F)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ _ _
  rw [← norm_iteratedFDeriv_fderiv]
  exact (L.norm_iteratedFDeriv_comp_left (n := j) hv (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

end KAWA
