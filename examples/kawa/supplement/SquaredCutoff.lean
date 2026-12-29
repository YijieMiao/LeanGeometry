module

public import CutoffError
import all CutoffError
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module

/-!
# A squared space-time cutoff for vector-valued parabolic equations

For the local metric equation of Tosatti, KAWA, Theorem 3.11, p. 23,
retain the product of the cutoff and the first spatial derivative as one
input. The commutator is polynomial in this variable. Its formula has no
division by the cutoff, including at the spatial and temporal edges.
-/

public section
noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped Topology NNReal ContDiff Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {n F E : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EU" => EuclideanSpace ℝ n

/-- The independent variables in order are the principal matrix, cutoff,
its time derivative, spatial derivative, spatial Hessian, the value of the
solution, and its spatial derivative multiplied by the cutoff. -/
abbrev SquaredInputs (n F : Type*) [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Matrix n n ℝ × ℝ × ℝ × (EuclideanSpace ℝ n →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ) × F ×
    (EuclideanSpace ℝ n →L[ℝ] F)

/-- Commutator of the nondivergence operator and multiplication by the
squared cutoff. The principal matrix need not be symmetric. -/
@[expose] def squaredCutoffRemainder (z : SquaredInputs n F) : F :=
  let e := EuclideanSpace.basisFun n ℝ
  let a := z.1
  let b := z.2.1
  let c := z.2.2.1
  let d := z.2.2.2.1
  let h := z.2.2.2.2.1
  let u := z.2.2.2.2.2.1
  let p := z.2.2.2.2.2.2
  (2 * b * c) • u - ∑ i, ∑ j, a i j •
    ((2 * b * h (e i) (e j) + 2 * d (e i) * d (e j)) • u +
      (2 * d (e i)) • p (e j) + (2 * d (e j)) • p (e i))

private theorem second_smul {x : E} {g : E → ℝ} {u : E → F}
    (hg : ContDiffAt ℝ 2 g x) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => g y • u y)) x v w =
      g x • fderiv ℝ (fderiv ℝ u) x v w + fderiv ℝ (fderiv ℝ g) x v w • u x +
      fderiv ℝ g x v • fderiv ℝ u x w + fderiv ℝ g x w • fderiv ℝ u x v := by
  have hw := hasFDerivAt_const w x (𝕜 := ℝ)
  have h₁ := (hg.differentiableAt two_ne_zero).hasFDerivAt.smul
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt).clm_apply hw)
  have h₂ := (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt).clm_apply
    hw).smul (hu.differentiableAt two_ne_zero).hasFDerivAt
  have he : (fun y => fderiv ℝ (fun z => g z • u z) y w) =ᶠ[𝓝 x]
      fun y => g y • fderiv ℝ u y w + fderiv ℝ g y w • u y := by
    filter_upwards [hg.eventually (by simp),hu.eventually (by simp)] with y hy hy'
    rw [fderiv_fun_smul (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero)]
    rfl
  have h := (((hg.smul hu).fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    ).clm_apply hw
  have hv := congrArg (fun L : E →L[ℝ] F => L v)
    (h.unique ((h₁.add h₂).congr_of_eventuallyEq he))
  simp [ContinuousLinearMap.smulRight_apply] at hv
  exact hv.trans (by abel)

private theorem second_square_smul {x : E} {g : E → ℝ} {u : E → F}
    (hg : ContDiffAt ℝ 2 g x) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => (g y)^2 • u y)) x v w =
      (g x)^2 • fderiv ℝ (fderiv ℝ u) x v w +
        ((2 * g x * fderiv ℝ (fderiv ℝ g) x v w +
          2 * fderiv ℝ g x v * fderiv ℝ g x w) • u x +
          (2 * fderiv ℝ g x v) • (g x • fderiv ℝ u x w) +
          (2 * fderiv ℝ g x w) • (g x • fderiv ℝ u x v)) := by
  simp only [pow_two]
  refine (second_smul (hg.mul hg) hu v w).trans ?_
  have hd := hg.differentiableAt two_ne_zero
  rw [show (fun y => g y * g y) = g*g from rfl,product_hessian hg hg v w,fderiv_mul hd hd]
  simp only [add_apply,smul_apply,smul_eq_mul]
  module

/-- Pointwise nondivergence equation for the squared cutoff. The time
derivatives are taken relative to the same arbitrary set. No regularity
or symmetry of the principal matrix is required for this identity. -/
theorem squared_cutoff_equation (a : ℝ → EU → Matrix n n ℝ) (χ : ℝ → EU → ℝ)
    (u f : ℝ → EU → F) {I : Set ℝ} {t : ℝ} {x : EU} {χt : ℝ}
    (hχ : ContDiffAt ℝ 2 (χ t) x) (hu : ContDiffAt ℝ 2 (u t) x)
    (hχt : HasDerivWithinAt (fun r => χ r x) χt I t)
    (hut : HasDerivWithinAt (fun r => u r x)
      (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) I t) :
    HasDerivWithinAt (fun r => (χ r x)^2 • u r x)
      (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (fun y => (χ t y)^2 • u t y)) x) +
        (χ t x)^2 • f t x +
        squaredCutoffRemainder (a t x,χ t x,χt,fderiv ℝ (χ t) x,
          fderiv ℝ (fderiv ℝ (χ t)) x,u t x,χ t x • fderiv ℝ (u t) x)) I t := by
  have he : matrixLap (a t x) (fderiv ℝ (fderiv ℝ (fun y => (χ t y)^2 • u t y)) x) =
      (χ t x)^2 • matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) +
        ((2 * χ t x * χt) • u t x -
          squaredCutoffRemainder (a t x,χ t x,χt,fderiv ℝ (χ t) x,
            fderiv ℝ (fderiv ℝ (χ t)) x,u t x,χ t x • fderiv ℝ (u t) x)) := by
    unfold squaredCutoffRemainder matrixLap
    simp only [sub_sub_cancel,smul_apply,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [second_square_smul hχ hu,smul_add,smul_comm (a t x i j) ((χ t x)^2)]
  rw [he]
  convert (hχt.pow 2).smul hut using 1
  norm_num
  module

/-- The polynomial is continuously differentiable in the independent
inputs including the weighted gradient. No finite-dimensionality of the
target is needed for differentiability. -/
theorem contDiff_squaredCutoffRemainder :
    ContDiff ℝ 1 (squaredCutoffRemainder (n := n) (F := F)) := by
  have hz : ContDiff ℝ 1 (fun z : SquaredInputs n F => z) := contDiff_id
  have ha (i j : n) : ContDiff ℝ 1 (fun z : SquaredInputs n F => z.1 i j) := by
    let L : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    exact L.contDiff.comp hz.fst
  have hb := hz.snd.fst
  have hc := hz.snd.snd.fst
  have hd := hz.snd.snd.snd.fst
  have hh := hz.snd.snd.snd.snd.fst
  have hu := hz.snd.snd.snd.snd.snd.fst
  have hp := hz.snd.snd.snd.snd.snd.snd
  let e := EuclideanSpace.basisFun n ℝ
  have h₂ : ContDiff ℝ 1 (fun _ : SquaredInputs n F => (2 : ℝ)) := contDiff_const
  have he (i : n) : ContDiff ℝ 1 (fun _ : SquaredInputs n F => e i) := contDiff_const
  unfold squaredCutoffRemainder
  refine (((h₂.mul hb).mul hc).smul hu).sub (ContDiff.sum fun i _ =>
    ContDiff.sum fun j _ => (ha i j).smul ?_)
  have di := hd.clm_apply (he i)
  have dj := hd.clm_apply (he j)
  have hij := (hh.clm_apply (he i)).clm_apply (he j)
  exact (((((h₂.mul hb).mul hij).add ((h₂.mul di).mul dj)).smul hu).add
    ((h₂.mul di).smul (hp.clm_apply (he j)))).add ((h₂.mul dj).smul (hp.clm_apply (he i)))

/-- A Lipschitz constant fixed by the input radius alone. -/
theorem exists_lipschitz_squaredCutoffRemainder [FiniteDimensional ℝ F] (R : ℝ≥0) :
    ∃ L : ℝ≥0, LipschitzOnWith L (squaredCutoffRemainder (n := n) (F := F))
      (Metric.closedBall 0 (R : ℝ)) :=
  (contDiff_squaredCutoffRemainder (n := n) (F := F)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall (0 : SquaredInputs n F) (R : ℝ))

end KAWA.Cutoff
