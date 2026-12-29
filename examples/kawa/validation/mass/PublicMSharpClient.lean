module

import KAWAMass

import Mathlib.Util.AssertNoSorry

open MeasureTheory

assert_no_sorry KAWA.Mass.sharp_integral

example {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B D : X → ℝ}
    {k : ℝ} (hk : 0 < k) (ha : Integrable A μ) (hb : Integrable B μ) (hd : Integrable D μ)
    (hn : ∀ x, 0 ≤ A x) (hn' : ∀ x, 0 ≤ B x) (hc : ∀ x, D x ^ 2 ≤ k * A x * B x)
    (hp : 0 < ∫ x, B x ∂μ) :
    (∫ x, D x ∂μ) ^ 2 ≤ k * (∫ x, A x ∂μ) * (∫ x, B x ∂μ) :=
  KAWA.Mass.sharp_integral hk ha hb hd hn hn' hc hp

-- The bound is attained even for a nonpositive integrand D = -B.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : X → ℝ}
    (hb : Integrable B μ) (hn : ∀ x, 0 ≤ B x) (hp : 0 < ∫ x, B x ∂μ) :
    (∫ x, -B x ∂μ) ^ 2 = 1 * (∫ x, B x ∂μ) * (∫ x, B x ∂μ) := by
  apply le_antisymm
  · exact KAWA.Mass.sharp_integral (D := fun x ↦ -B x) one_pos hb hb hb.neg hn hn
      (fun x ↦ by rw [neg_sq, one_mul, sq]) hp
  · rw [integral_neg, neg_sq, sq, one_mul]

#print axioms KAWA.Mass.sharp_integral
