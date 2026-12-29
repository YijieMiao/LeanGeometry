module

public import SquaredCutoff
public import WeightedCompose
import Mathlib.Util.AssertNoSorry

/-!
# Squared cutoff clients

Check the ordering of the independent inputs, the sign of the error term,
and the composition estimate with a fixed sup radius.
-/

namespace KAWA.SquaredCutoffClient
open Set Filter KAWA.Cutoff
open scoped NNReal Topology Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Cutoff.SquaredInputs
#print axioms KAWA.Cutoff.SquaredInputs
assert_no_sorry KAWA.Cutoff.squaredCutoffRemainder
#print axioms KAWA.Cutoff.squaredCutoffRemainder
assert_no_sorry KAWA.Cutoff.squared_cutoff_equation
#print axioms KAWA.Cutoff.squared_cutoff_equation
assert_no_sorry KAWA.Cutoff.contDiff_squaredCutoffRemainder
#print axioms KAWA.Cutoff.contDiff_squaredCutoffRemainder
assert_no_sorry KAWA.Cutoff.exists_lipschitz_squaredCutoffRemainder
#print axioms KAWA.Cutoff.exists_lipschitz_squaredCutoffRemainder

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ ι
local notation "Aₘ" => Matrix ι ι ℝ

example : SquaredInputs ι F = (Aₘ × ℝ × ℝ × (V →L[ℝ] ℝ) ×
    (V →L[ℝ] V →L[ℝ] ℝ) × F × (V →L[ℝ] F)) := rfl

example (A : Aₘ) (b c : ℝ) (db : V →L[ℝ] ℝ) (h : V →L[ℝ] V →L[ℝ] ℝ)
    (v : F) (G : V →L[ℝ] F) :
    squaredCutoffRemainder (A,b,c,db,h,v,G) =
      let e := EuclideanSpace.basisFun ι ℝ
      (2*b*c) • v - ∑ i, ∑ j, A i j •
        ((2*b*h (e i) (e j) + 2*db (e i)*db (e j)) • v +
          (2*db (e i)) • G (e j) + (2*db (e j)) • G (e i)) := rfl

example (A : ℝ → V → Aₘ) (η : ℝ → V → ℝ) (v g : ℝ → V → F) {J : Set ℝ}
    {s : ℝ} {y : V} {b : ℝ} (he : ContDiffAt ℝ 2 (η s) y) (hv : ContDiffAt ℝ 2 (v s) y)
    (het : HasDerivWithinAt (fun q => η q y) b J s)
    (hvt : HasDerivWithinAt (fun q => v q y)
      (matrixLap (A s y) (fderiv ℝ (fderiv ℝ (v s)) y) + g s y) J s) :
    HasDerivWithinAt (fun q => (η q y)^2 • v q y)
      (matrixLap (A s y) (fderiv ℝ (fderiv ℝ (fun z => (η s z)^2 • v s z)) y) +
        (η s y)^2 • g s y + squaredCutoffRemainder
          (A s y,η s y,b,fderiv ℝ (η s) y,fderiv ℝ (fderiv ℝ (η s)) y,
            v s y,η s y • fderiv ℝ (v s) y)) J s :=
  squared_cutoff_equation A η v g he hv het hvt

example : ContDiff ℝ 1 (squaredCutoffRemainder : SquaredInputs ι F → F) :=
  contDiff_squaredCutoffRemainder

example [FiniteDimensional ℝ F] (B : ℝ≥0) :
    ∃ L : ℝ≥0, LipschitzOnWith L (squaredCutoffRemainder : SquaredInputs ι F → F)
      (Metric.closedBall 0 (B : ℝ)) :=
  exists_lipschitz_squaredCutoffRemainder B

example [FiniteDimensional ℝ F] (B : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint V)} {z : ParabolicPoint V → SquaredInputs ι F}
      {α C : ℝ≥0}, (∀ p ∈ S, ‖z p‖ ≤ B) → Controlled α C S z →
      (∀ p ∈ S, ‖squaredCutoffRemainder (z p)‖ ≤ K) ∧
      Controlled α (K*(1+C)) S (fun p => squaredCutoffRemainder (z p)) :=
  exists_smooth_control_with_sup B (squaredCutoffRemainder (n := ι) (F := F))
    (contDiff_squaredCutoffRemainder (n := ι) (F := F)).contDiffOn

end KAWA.SquaredCutoffClient
