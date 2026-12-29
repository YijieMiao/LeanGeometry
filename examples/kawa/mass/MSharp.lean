module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! # An integral Cauchy–Schwarz estimate for pointwise product bounds -/

public section
namespace KAWA.Mass
open MeasureTheory

/-- Integrate a pointwise quadratic bound with the same constant.
The two scaling factors are the integrals of `B` and `D`, so no pointwise
division is needed and the functions may vanish. -/
theorem sharp_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B D : X → ℝ}
    {k : ℝ} (hk : 0 < k) (ha : Integrable A μ) (hb : Integrable B μ) (hd : Integrable D μ)
    (hn : ∀ x, 0 ≤ A x) (hn' : ∀ x, 0 ≤ B x) (hc : ∀ x, D x ^ 2 ≤ k * A x * B x)
    (hp : 0 < ∫ x, B x ∂μ) :
    (∫ x, D x ∂μ) ^ 2 ≤ k * (∫ x, A x ∂μ) * (∫ x, B x ∂μ) := by
  let b := ∫ x, B x ∂μ
  let d := ∫ x, D x ∂μ
  have hpoint (x : X) : 2 * (b * d) * D x ≤ b ^ 2 * k * A x + d ^ 2 * B x := by
    rw [mul_assoc]
    apply two_mul_le_add_of_sq_le_mul
      (mul_nonneg (mul_nonneg (sq_nonneg b) hk.le) (hn x))
      (mul_nonneg (sq_nonneg d) (hn' x))
    rw [mul_pow, mul_pow]
    calc
      _ ≤ b ^ 2 * d ^ 2 * (k * A x * B x) :=
        mul_le_mul_of_nonneg_left (hc x) (mul_nonneg (sq_nonneg b) (sq_nonneg d))
      _ = _ := by ring
  have hsum : (∫ x, 2 * (b * d) * D x ∂μ) ≤ ∫ x, b ^ 2 * k * A x + d ^ 2 * B x ∂μ :=
    integral_mono (hd.const_mul _) ((ha.const_mul _).add (hb.const_mul _)) hpoint
  rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hsum
  refine le_of_mul_le_mul_of_pos_right (le_of_add_le_add_left (a := d ^ 2 * b) ?_) hp
  change d ^ 2 * b + d ^ 2 * b ≤ d ^ 2 * b + k * (∫ x, A x ∂μ) * b * b
  calc
    _ = 2 * (b * d) * d := by ring
    _ ≤ b ^ 2 * k * (∫ x, A x ∂μ) + d ^ 2 * b := hsum
    _ = _ := by ring

end KAWA.Mass
