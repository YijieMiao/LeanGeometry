module

public import ShiftHessian
import Mathlib.Util.AssertNoSorry

/-!
# Independent clients of localized Hessian recovery
-/

namespace KAWA.LocalShiftClient
open KAWA.LocalShift
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "J" => ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))

assert_no_sorry KAWA.LocalShift.shift
#print axioms KAWA.LocalShift.shift
assert_no_sorry KAWA.LocalShift.rankOne
#print axioms KAWA.LocalShift.rankOne
assert_no_sorry KAWA.LocalShift.recover
#print axioms KAWA.LocalShift.recover
assert_no_sorry KAWA.LocalShift.rankOne_apply
#print axioms KAWA.LocalShift.rankOne_apply
assert_no_sorry KAWA.LocalShift.recover_fst
#print axioms KAWA.LocalShift.recover_fst
assert_no_sorry KAWA.LocalShift.recover_snd
#print axioms KAWA.LocalShift.recover_snd
assert_no_sorry KAWA.LocalShift.recover_zero
#print axioms KAWA.LocalShift.recover_zero
assert_no_sorry KAWA.LocalShift.fderiv_shift_apply
#print axioms KAWA.LocalShift.fderiv_shift_apply
assert_no_sorry KAWA.LocalShift.rankOne_inverse
#print axioms KAWA.LocalShift.rankOne_inverse
assert_no_sorry KAWA.LocalShift.contDiff_shift
#print axioms KAWA.LocalShift.contDiff_shift
assert_no_sorry KAWA.LocalShift.recover_comp
#print axioms KAWA.LocalShift.recover_comp
assert_no_sorry KAWA.LocalShift.contDiffAt_rankOne
#print axioms KAWA.LocalShift.contDiffAt_rankOne
assert_no_sorry KAWA.LocalShift.contDiffAt_recover
#print axioms KAWA.LocalShift.contDiffAt_recover
assert_no_sorry KAWA.LocalShift.recover_of_notMem_tsupport
#print axioms KAWA.LocalShift.recover_of_notMem_tsupport
assert_no_sorry KAWA.LocalShift.exists_shift_radius
#print axioms KAWA.LocalShift.exists_shift_radius
assert_no_sorry KAWA.LocalShift.exists_uniform_recover
#print axioms KAWA.LocalShift.exists_uniform_recover
assert_no_sorry KAWA.LocalShift.exists_recover_lipschitz
#print axioms KAWA.LocalShift.exists_recover_lipschitz

example (χ : E → ℝ) (a y : E) : shift χ a y = y + χ y • a := rfl

example (χ : E → ℝ) (a y v : E) (hχ : DifferentiableAt ℝ χ y)
    (hne : 1 + fderiv ℝ χ y a ≠ 0) :
    fderiv ℝ (shift χ a) y (rankOne χ a y v) = v ∧
    rankOne χ a y (fderiv ℝ (shift χ a) y v) = v :=
  rankOne_inverse hχ hne v

example (χ u : E → ℝ) (a y : E) (hχ : ContDiff ℝ ∞ χ)
    (hne : 1 + fderiv ℝ χ y a ≠ 0) (hu : ContDiffAt ℝ 2 u (y + χ y • a)) :
    recover χ a y (fderiv ℝ (fun z => u (z + χ z • a)) y,
      fderiv ℝ (fderiv ℝ (fun z => u (z + χ z • a))) y) =
      (fderiv ℝ u (y + χ y • a), fderiv ℝ (fderiv ℝ u) (y + χ y • a)) :=
  recover_comp (a := a) (y := y) hχ hne hu

variable [FiniteDimensional ℝ E]

example {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ a ∈ Metric.closedBall (0 : E) r, ∀ x,
        1 / 2 < 1 + fderiv ℝ χ x a ∧
        ContDiffAt ℝ ∞ (fun p : E × E => recover χ p.1 p.2) (a,x)) ∧
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Metric.closedBall (0 : E) r, ∀ x,
        ‖iteratedFDeriv ℝ k (fun q : E × E =>
          recover χ q.1 q.2 - ContinuousLinearMap.id ℝ J) (a,x)‖ ≤ B :=
  exists_uniform_recover hχ hc

example {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a ∈ Metric.closedBall (0 : E) r, ∀ x y,
      ‖recover χ a x - ContinuousLinearMap.id ℝ J‖ ≤ C * ‖a‖ ∧
      ‖recover χ a x - recover χ a y‖ ≤ C * ‖a‖ * ‖x - y‖ :=
  exists_recover_lipschitz hχ hc

-- Test the term involving the full real Hessian on two independent directions.
example {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y,
      ContDiffAt ℝ ∞ (fun p : E × E => recover χ p.1 p.2) (a,y) ∧
      ∀ u : E → ℝ, ContDiffAt ℝ 2 u (y + χ y • a) → ∀ v w : E,
        let f := fun x => u (x + χ x • a)
        let R := rankOne χ a y
        fderiv ℝ (fderiv ℝ u) (y + χ y • a) v w =
          fderiv ℝ (fderiv ℝ f) y (R v) (R w) -
            fderiv ℝ f y (R a) * fderiv ℝ (fderiv ℝ χ) y (R v) (R w) := by
  obtain ⟨r,hr,h,_⟩ := exists_uniform_recover hχ hc
  refine ⟨r,hr,fun a ha y => ⟨(h a ha y).2,?_⟩⟩
  intro u hu v w
  have he := recover_comp hχ ((show (0 : ℝ) < 1 / 2 by norm_num).trans (h a ha y).1).ne'
    (u := u) hu
  exact (congrArg (fun j : J => j.2 v w) he).symm

end KAWA.LocalShiftClient
