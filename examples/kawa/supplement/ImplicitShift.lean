module

public import ShiftDerivative
import all LeanGeometry.Analysis.PDE.TranslationJets

/-!
# Constructing the branch in the full graph norm

Parameter continuity is not inferred by translating an arbitrary Hölder
function. The implicit function theorem produces a smooth branch directly
in the original norm. Identifying its scalar values requires a separate
comparison with the pulled-back solution.
-/

public section
namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
/-- The unshifted inverse estimate suffices to solve the parameter equation
on a neighborhood, without a continuity assumption on translations. -/
theorem exists_smooth_residual_branch [FiniteDimensional ℝ E]
    (D : Z ≃L[ℝ] Y) (F : Z → Y) (v : Z)
    (hF : ContDiffAt ℝ ∞ F v)
    (hd : ∀ z, ‖D.symm (fderiv ℝ F v z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (Φ : E × Z → Y) (he : (fun w ↦ Φ (0,w)) =ᶠ[𝓝 v] F)
    (hΦ : ContDiffAt ℝ ∞ Φ (0,v)) :
    ∃ b : E → Z, b 0 = v ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ a in 𝓝 0, Φ (a,b a) = F v) ∧
      ∀ᶠ p in 𝓝 ((0 : E),v), Φ p = F v ↔ b p.1 = p.2 := by
  let := FiniteDimensional.completeSpace ℝ E
  let A := ContinuousLinearMap.inr ℝ E Z
  have hp : HasFDerivAt Φ (fderiv ℝ Φ (0,v)) (A v) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (Φ ∘ A) (fderiv ℝ F v) v :=
    (hF.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he
  have hA := (hp.comp v A.hasFDerivAt).unique hf
  have hi : ((fderiv ℝ Φ (0,v)).comp A).IsInvertible := by
    rw [hA]
    refine invertible_of_contraction D _ (ρ := 1/2) (by norm_num) ?_
    intro z
    simpa using hd z
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have eq : Φ (0,v) = F v := he.self_of_nhds
  refine ⟨_,hΦ.implicitFunction_apply_self hn hi,hΦ.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · rw [← eq]
    exact hΦ.eventually_apply_implicitFunction hn hi
  · rw [← eq]
    exact hΦ.eventually_apply_eq_iff_implicitFunction hn hi

end LeanGeometry
