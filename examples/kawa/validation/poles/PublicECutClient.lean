module

import KAWAPoles
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Util.AssertNoSorry

/-! # A convex increasing cutoff with an affine tail -/

namespace KAWA.CT
open Set
open scoped ContDiff

example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ deriv f x) ∧
    (∀ x, deriv f x ≤ 1) ∧ (∀ x, 0 ≤ deriv (deriv f) x) ∧
    (∀ x : ℝ, x ≤ 0 → f x = 0) ∧ (∀ x : ℝ, 1 ≤ x → deriv f x = 1) :=
  exists_convex_cut

example {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x : ℝ, 1 ≤ x → deriv f x = 1) :
    ∃ c : ℝ, ∀ x : ℝ, 1 ≤ x → f x = x + c :=
  convex_cut_tail hf hd

example : ∃ (χ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ χ ∧ ConvexOn ℝ univ χ ∧
    Monotone χ ∧ (∀ x, deriv χ x ≤ 1) ∧ (∀ x, x ≤ 0 → χ x = 0) ∧
    ∀ x, 1 ≤ x → χ x = x + c := by
  obtain ⟨χ,hs,hm,hu,hc,hz,hd⟩ := exists_convex_cut
  obtain ⟨c,he⟩ := convex_cut_tail hs hd
  have hh := contDiff_infty_iff_deriv.mp hs
  refine ⟨χ,c,hs,?_,monotone_of_deriv_nonneg hh.1 hm,hu,hz,he⟩
  exact convexOn_of_deriv2_nonneg' (convex_univ) hh.1.differentiableOn
    (contDiff_infty_iff_deriv.mp hh.2).1.differentiableOn (fun x _ ↦ hc x)

assert_no_sorry KAWA.CT.exists_convex_cut
assert_no_sorry KAWA.CT.convex_cut_tail
#print axioms KAWA.CT.exists_convex_cut
#print axioms KAWA.CT.convex_cut_tail

end KAWA.CT
