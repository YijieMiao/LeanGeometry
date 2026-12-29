module

public import WeightedLower
public import WeightedGradient
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module

/-!
# Recovering the gradient under a squared space-time cutoff

For a vector-valued field u the term χ² Du differs from D(χ² u) by
twice the rank-one map v ↦ χ Dχ(v) u. The Lipschitz constant of this
correction uses only lower-order data. The remaining dependence on
second derivatives in the half-weight estimate is through a square root.
-/

public section
namespace KAWA.Cutoff
open Set
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B M L : ℝ≥0}

private theorem rank_one_dist {a b : ℝ} {A D : E →L[ℝ] ℝ} {u v : F} {d : ℝ}
    (ha : ‖b‖ ≤ 1) (hA : ‖A‖ ≤ B) (hD : ‖D‖ ≤ B) (hu : ‖u‖ ≤ M)
    (hab : dist a b ≤ B*d) (hAD : dist A D ≤ B*d) (huv : dist u v ≤ M*d) :
    dist (a • A.smulRight u) (b • D.smulRight v) ≤
      ((B*B+2*B)*M : ℝ≥0) * d := by
  have hd : 0 ≤ (B : ℝ)*d := dist_nonneg.trans hab
  rw [dist_eq_norm] at hab hAD huv ⊢
  have hf : ‖A.smulRight u - D.smulRight v‖ ≤ B*d*M + B*(M*d) := by
    rw [show A.smulRight u - D.smulRight v = (A-D).smulRight u + D.smulRight (u-v) by
      ext z
      simp only [sub_apply,add_apply,ContinuousLinearMap.smulRight_apply]
      module]
    apply (norm_add_le _ _).trans
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add (mul_le_mul hAD hu (norm_nonneg _) hd)
      (mul_le_mul hD huv (norm_nonneg _) B.coe_nonneg)
  rw [show a • A.smulRight u - b • D.smulRight v =
    b • (A.smulRight u - D.smulRight v) + (a-b) • A.smulRight u by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,ContinuousLinearMap.norm_smulRight_apply]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hf)
    (mul_le_mul hab (mul_le_mul hA hu (norm_nonneg _) B.coe_nonneg)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hd)).trans_eq ?_
  push_cast
  ring

/-- Product rule with the correction displayed as a rank-one operator. -/
theorem squared_cutoff_gradient {χ : E → ℝ} {u : E → F} {x : E}
    (hd : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    χ x ^ 2 • fderiv ℝ u x =
      fderiv ℝ (fun y ↦ χ y ^ 2 • u y) x -
        (2 : ℝ) • (χ x • (fderiv ℝ χ x).smulRight (u x)) := by
  have h := ((hd.hasFDerivAt.mul hd.hasFDerivAt).smul hu.hasFDerivAt).fderiv
  simp only [sq]
  change _ = fderiv ℝ ((χ * χ) • u) x - _
  rw [h]
  ext z
  simp only [Pi.mul_apply,sub_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  module

variable {S : Set (ParabolicPoint E)} {χ : ℝ → E → ℝ} {u : ℝ → E → F}

/-- Recover χ² Du with a constant affine in the bound L on D(χ² u).
All differentiability assumptions here are spatial. -/
theorem weighted_gradient_lipschitz
    (hd : ∀ p ∈ S, DifferentiableAt ℝ (χ p.time) p.space ∧
      DifferentiableAt ℝ (u p.time) p.space)
    (hc : ∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1)
    (hD : ∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B)
    (hu : ∀ p ∈ S, ‖u p.time p.space‖ ≤ M)
    (hχ : LipschitzOnWith B (fun p ↦ χ p.time p.space) S)
    (hχ' : LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S)
    (hU : LipschitzOnWith M (fun p ↦ u p.time p.space) S)
    (hV : LipschitzOnWith L (fun p ↦ fderiv ℝ (fun y ↦ χ p.time y ^ 2 • u p.time y)
      p.space) S) :
    LipschitzOnWith (L + 2 * (B*B + 2*B) * M)
      (fun p ↦ χ p.time p.space ^ 2 • fderiv ℝ (u p.time) p.space) S := by
  let f := fun p : ParabolicPoint E ↦
    χ p.time p.space • (fderiv ℝ (χ p.time) p.space).smulRight (u p.time p.space)
  have hf : LipschitzOnWith ((B*B + 2*B)*M) f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    exact rank_one_dist (by rw [Real.norm_of_nonneg (hc q hq).1]; exact (hc q hq).2)
      (hD p hp) (hD q hq) (hu p hp) (hχ.dist_le_mul p hp q hq) (hχ'.dist_le_mul p hp q hq)
      (hU.dist_le_mul p hp q hq)
  have hl := hV.sub (hf.add hf)
  rw [show (B*B+2*B)*M + (B*B+2*B)*M = 2*(B*B+2*B)*M by ring] at hl
  intro p hp q hq
  dsimp only
  rw [squared_cutoff_gradient (hd p hp).1 (hd p hp).2,
    squared_cutoff_gradient (hd q hq).1 (hd q hq).2,two_smul,two_smul]
  exact hl hp hq

end KAWA.Cutoff
