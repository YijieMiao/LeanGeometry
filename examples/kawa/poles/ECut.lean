module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # A smooth convex truncation for gluing potentials

Integrate a monotone smooth transition between slopes zero and one.
The constant shift on the affine region is independent of the argument. -/

public section
namespace KAWA.CT
open Set MeasureTheory Real
open scoped ContDiff

/-- A smooth nondecreasing convex cutoff with slopes between zero and one.
It vanishes on the nonpositive half-line and has unit slope from one on. -/
theorem exists_convex_cut :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ deriv χ x) ∧ (∀ x, deriv χ x ≤ 1) ∧
      (∀ x, 0 ≤ deriv (deriv χ) x) ∧ (∀ x : ℝ, x ≤ 0 → χ x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → deriv χ x = 1) := by
  let χ (x : ℝ) := ∫ y in (0 : ℝ)..x, smoothTransition y
  have hc := smoothTransition.continuous
  have hd (x : ℝ) : HasDerivAt χ (smoothTransition x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv χ = smoothTransition := funext fun x ↦ (hd x).deriv
  refine ⟨χ,contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,?_⟩,?_⟩
  · rw [he]
    exact smoothTransition.contDiff
  rw [he]
  refine ⟨smoothTransition.nonneg, smoothTransition.le_one,
    fun _ ↦ smoothTransition.monotone.deriv_nonneg, ?_, fun _ hx ↦ smoothTransition.one_of_one_le hx⟩
  intro x hx
  have hz : EqOn smoothTransition (fun _ ↦ (0 : ℝ)) (uIcc 0 x) := by
    rw [uIcc_of_ge hx]
    exact fun _ hy ↦ smoothTransition.zero_of_nonpos hy.2
  unfold χ
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_const, smul_zero]

/-- The unit-slope region has one common affine offset. -/
theorem convex_cut_tail {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ)
    (hd : ∀ x : ℝ, 1 ≤ x → deriv χ x = 1) :
    ∃ c : ℝ, ∀ x : ℝ, 1 ≤ x → χ x = x + c := by
  refine ⟨χ 1 - 1, fun x hx ↦ ?_⟩
  have h := contDiff_infty_iff_deriv.mp hs
  have hi := intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ h.1 y)
    (h.2.continuous.intervalIntegrable 1 x)
  have he : EqOn (deriv χ) (fun _ ↦ (1 : ℝ)) (uIcc 1 x) := by
    rw [uIcc_of_le hx]
    exact fun y hy ↦ hd y hy.1
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at hi
  linarith

end KAWA.CT
