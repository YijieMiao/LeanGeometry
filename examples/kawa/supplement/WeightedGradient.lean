module

public import CutoffError
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

/-!
# Recovering a half-Hölder gradient under a squared cutoff

In the metric system the source contains a quadratic expression in the
first derivatives. Write χ² (Du ⊗ Du) as (χ Du) ⊗ (χ Du). A Lipschitz
estimate for χ² Du and a uniform bound for Du control χ Du even at the
edge of the cutoff. The square root permits absorption in a Hessian bound.
-/

public section
namespace KAWA.Cutoff
open Set
open scoped NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem split_weight {u v : F} {a b M B L d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hba : b ≤ a) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hd : |a-b| ≤ B*d) (hw : ‖a^2 • u - b^2 • v‖ ≤ L*d) :
    ‖a • u - b • v‖^2 ≤ (2*M*(L + B*M))*d := by
  have hM := (norm_nonneg u).trans hu
  have h₁ : ‖a • u - b • v‖ ≤ 2*M*a := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1]
    nlinarith only [mul_le_mul_of_nonneg_left hu ha.1, mul_le_mul_of_nonneg_left hv hb.1,
      mul_le_mul_of_nonneg_right hba hM]
  have h₂ : a * ‖a • u - b • v‖ ≤ (L+B*M)*d := by
    rw [← show ‖a • (a • u - b • v)‖ = a * ‖a • u - b • v‖ by
      rw [norm_smul, Real.norm_of_nonneg ha.1],
      show a • (a • u - b • v) = (a^2 • u - b^2 • v) - (a-b) • (b • v) by module]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hb.1]
    have h := mul_le_mul hd ((mul_le_of_le_one_left (norm_nonneg v) hb.2).trans hv)
      (mul_nonneg hb.1 (norm_nonneg v)) ((abs_nonneg _).trans hd)
    linarith only [h,hw]
  rw [sq]
  exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans (by
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*M by positivity)])

private theorem weighted_dist {u v : F} {a b M B L d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hd : dist a b ≤ B*d) (hw : dist (a^2 • u) (b^2 • v) ≤ L*d) :
    dist (a • u) (b • v)^2 ≤ (2*M*(L + B*M))*d := by
  rcases le_total b a with h|h
  · rw [dist_eq_norm]
    exact split_weight ha hb h hu hv (by rwa [Real.dist_eq] at hd) (by rwa [dist_eq_norm] at hw)
  · rw [dist_comm,dist_eq_norm]
    exact split_weight hb ha h hv hu (by rwa [dist_comm,Real.dist_eq] at hd)
      (by rwa [dist_comm,dist_eq_norm] at hw)

omit [NormedSpace ℝ E] in
theorem half_weight_control {S : Set (ParabolicPoint E)}
    {f : ParabolicPoint E → F} {χ : ParabolicPoint E → ℝ} {M B L : ℝ≥0}
    (hχ : ∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1)
    (hf : ∀ p ∈ S, ‖f p‖ ≤ M) (hc : LipschitzOnWith B χ S)
    (hw : LipschitzOnWith L (fun p ↦ χ p ^ 2 • f p) S) :
    Controlled (1/2) (M + NNReal.sqrt (2*M*(L+B*M))) S (fun p ↦ χ p • f p) := by
  constructor
  · intro p hp
    rw [norm_smul,Real.norm_of_nonneg (hχ p hp).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ p hp).2).trans
      ((hf p hp).trans (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le)))
  · apply HolderOnWith.holderWith
    intro p hp q hq
    have h := weighted_dist (hχ p hp) (hχ q hq) (hf p hp) (hf q hq)
      (hc.dist_le_mul p hp q hq) (hw.dist_le_mul p hp q hq)
    rw [edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_rpow,coe_nndist,coe_nndist,NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_ofNat,← Real.sqrt_eq_rpow,NNReal.coe_add,Real.coe_sqrt]
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat]
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left M.coe_nonneg)
      (Real.sqrt_nonneg _))

end KAWA.Cutoff
