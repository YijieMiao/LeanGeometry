module

import KAWAPoles
import Mathlib.Util.AssertNoSorry

/-! # Testing the convex cut with a fixed Hermitian background -/

namespace KAWA.CT
open scoped ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {f : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ} {χ : ℝ → ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example (hf : ContDiffAt ℝ 2 f x) (hs : ContDiff ℝ ∞ χ)
    (hc : 0 ≤ deriv (deriv χ) (f x)) :
    deriv χ (f x) • leviMatrix (fderiv ℝ (fderiv ℝ f) x) ≤
      leviMatrix (fderiv ℝ (fderiv ℝ (χ ∘ f)) x) :=
  levi_cut hf hs hc

-- In the transition region the lower bounds before and after adding f
-- contribute with complementary weights. Neither bound has to be positive.
example (hf : ContDiffAt ℝ 2 f x) (hs : ContDiff ℝ ∞ χ)
    (hc : 0 ≤ deriv (deriv χ) (f x)) (h₀ : 0 ≤ deriv χ (f x)) (h₁ : deriv χ (f x) ≤ 1)
    {A B C : Mat} (hB : B ≤ A) (hC : C ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ f) x)) :
    (1 - deriv χ (f x)) • B + deriv χ (f x) • C ≤
      A + leviMatrix (fderiv ℝ (fderiv ℝ (χ ∘ f)) x) := by
  have h := add_le_add (smul_le_smul_of_nonneg_left hB (sub_nonneg.mpr h₁))
    (smul_le_smul_of_nonneg_left hC h₀)
  rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at h
  exact h.trans (add_le_add le_rfl (levi_cut hf hs hc))

example {g : (Fin n → ℂ) → ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (C : ℝ) (hs : ContDiff ℝ ∞ χ) (hc : 0 ≤ deriv (deriv χ) (f x - g x + C)) :
    deriv χ (f x - g x + C) •
      (leviMatrix (fderiv ℝ (fderiv ℝ f) x) - leviMatrix (fderiv ℝ (fderiv ℝ g) x)) ≤
      leviMatrix (fderiv ℝ (fderiv ℝ (fun z ↦ χ (f z - g z + C))) x) :=
  levi_cut_sub hf hg C hs hc

assert_no_sorry KAWA.CT.levi_cut_sub
#print axioms KAWA.CT.levi_cut_sub
assert_no_sorry KAWA.CT.levi_cut
#print axioms KAWA.CT.levi_cut

end KAWA.CT
