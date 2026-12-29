module

import EBlendLevi
import Mathlib.Util.AssertNoSorry

/-! # Testing a smooth maximum after two independent normalizations -/

namespace KAWA.CT
open scoped ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {f g : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}

example (hf : ContDiffAt ℝ 2 f x) (k : ℝ) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun z ↦ f z + k)) x) =
      leviMatrix (fderiv ℝ (fderiv ℝ f) x) :=
  levi_shift hf k

example (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hn : ∀ z, 0 ≤ deriv χ z)
    (ho : ∀ z, deriv χ z ≤ 1) (hc : ∀ z, 0 ≤ deriv (deriv χ) z)
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ f) x))
    (hB : B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ g) x)) :
    B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ (fun z ↦ f z + χ (g z - f z))) x) :=
  levi_blend hf hg hs hn ho hc hA hB

-- Both normalizations can be chosen after fixing the common bound.
example (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hn : ∀ z, 0 ≤ deriv χ z)
    (ho : ∀ z, deriv χ z ≤ 1) (hc : ∀ z, 0 ≤ deriv (deriv χ) z)
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ f) x))
    (hB : B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ g) x)) (k l : ℝ) :
    B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ
      (fun z ↦ (f z + k) + χ ((g z + l) - (f z + k)))) x) := by
  refine levi_blend (hf.add (contDiffAt_const (c := k))) (hg.add (contDiffAt_const (c := l)))
    hs hn ho hc ?_ ?_
  · rwa [levi_shift hf k]
  · rwa [levi_shift hg l]

assert_no_sorry KAWA.CT.levi_blend
assert_no_sorry KAWA.CT.levi_shift
#print axioms KAWA.CT.levi_blend
#print axioms KAWA.CT.levi_shift

end KAWA.CT
