module

public import AbsorbGradient
public import WeightedComposeGrowth
public import WeightedLowerProduct
public import SquaredCutoff

/-!
# Nonlinear local estimate without an input Hölder bound on the gradient

For a squared cutoff, the scaled source is a smooth function of bounded
data and the first derivative multiplied by one power of the cutoff.
In particular this covers a variable quadratic polynomial in the gradient.
All real spatial Hessian components are estimated up to both time faces.
-/

public section
noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "Q(" t ")" => parabolicCylinder J(t) (univ : Set EU)
local notation "H(" u "," t "," x ")" => fderiv ℝ (fderiv ℝ (u t)) x
local notation "V(" χ "," u ")" => (fun t y ↦ (χ t y : ℝ)^2 • u t y)

abbrev LowerData (n F Z : Type*) [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Z × Matrix n n ℝ × ℝ × ℝ × (EuclideanSpace ℝ n →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ) × F

/-- All bounded data preceding the weighted gradient in the scaled equation. -/
@[expose] def lowerData (y : ParabolicPoint EU → Z) (a : ℝ → EU → M)
    (χ c : ℝ → EU → ℝ) (u : ℝ → EU → F) (p : ParabolicPoint EU) : LowerData n F Z :=
  (y p, a p.time p.space, χ p.time p.space, c p.time p.space,
    fderiv ℝ (χ p.time) p.space, H(χ,p.time,p.space), u p.time p.space)

/-- The full residual as a function of its independent arguments. -/
@[expose] def fullResidual (P : Z × (EU →L[ℝ] F) → F)
    (p : LowerData n F Z × (EU →L[ℝ] F)) : F :=
  P (p.1.1,p.2) + squaredCutoffRemainder
    (p.1.2.1,p.1.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2.1,p.1.2.2.2.2.2.1,p.1.2.2.2.2.2.2,p.2)

omit [DecidableEq n] [Nonempty n] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ F] in
theorem contDiff_fullResidual (P : Z × (EU →L[ℝ] F) → F) (hP : ContDiff ℝ 1 P) :
    ContDiff ℝ 1 (fullResidual P) := by
  unfold fullResidual
  exact (hP.comp (by fun_prop)).add
    ((contDiff_squaredCutoffRemainder (n := n) (F := F)).comp (by fun_prop))

omit [DecidableEq n] [Nonempty n] in
theorem fullResidual_bound (P : Z × (EU →L[ℝ] F) → F) (hP : ContDiff ℝ 1 P)
    (B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)) (y : ParabolicPoint EU → Z)
      (a : ℝ → EU → M) (χ c : ℝ → EU → ℝ) (u : ℝ → EU → F),
      Controlled (1/2) B S (lowerData y a χ c u) →
      (∀ p ∈ S, DifferentiableAt ℝ (χ p.time) p.space ∧
        DifferentiableAt ℝ (u p.time) p.space) →
      (∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B) →
      (∀ p ∈ S, ‖u p.time p.space‖ ≤ B) →
      (∀ p ∈ S, ‖fderiv ℝ (u p.time) p.space‖ ≤ B) →
      LipschitzOnWith B (fun p ↦ χ p.time p.space) S →
      LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S →
      LipschitzOnWith B (fun p ↦ u p.time p.space) S →
      ∀ L : ℝ≥0, LipschitzOnWith L (fun p ↦ fderiv ℝ (V(χ,u) p.time) p.space) S →
        Controlled (1/2) (C*(1+NNReal.sqrt L)) S
          (fun p ↦ fullResidual P (lowerData y a χ c u p,
            χ p.time p.space • fderiv ℝ (u p.time) p.space)) := by
  obtain ⟨K,hK⟩ := exists_smooth_sqrt_control (E := EU) (max B B) (fullResidual P)
    (contDiff_fullResidual P hP).contDiffOn
  obtain ⟨A,hA⟩ := half_weight_sqrt_control_affine
    (E := EU) (F := EU →L[ℝ] F) B B 1 (2*(B*B+2*B)*B)
  refine ⟨K*(1+max B A),?_⟩
  intro S y a χ c u hd hs hc hD hu hDu hχ hχ' hU L hL
  have hl := weighted_gradient_lipschitz hs hc hD hu hχ hχ' hU hL
  obtain ⟨h₁,h₂⟩ := hA (f := fun p ↦ fderiv ℝ (u p.time) p.space) (L := L)
    hc hDu hχ (by rwa [one_mul])
  exact hK (prod_sup hd.1 h₁) ((hd.to_sqrt L).prodMk_sqrt h₂)

end KAWA.Cutoff
