module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # The alternating minor of two first derivatives integrates to zero -/

namespace KAWA.Elliptic
open MeasureTheory Set
open scoped ContDiff
set_option maxHeartbeats 900000

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
variable {U : Set (EuclideanSpace ℝ (Fin m))} {f g : EuclideanSpace ℝ (Fin m) → ℝ}

example (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (a b : E) :
    (∫ x in U, fderiv ℝ f x a * fderiv ℝ g x b) =
      ∫ x in U, fderiv ℝ f x b * fderiv ℝ g x a :=
  integral_fderiv_mul_swap ho hf hg hc hs a b

-- The first function may have arbitrary values outside the open set.
example (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (a b : E) :
    (∫ x in U, fderiv ℝ f x a * fderiv ℝ g x b -
      fderiv ℝ f x b * fderiv ℝ g x a) = 0 := by
  have hi (v w : E) :
      IntegrableOn (fun x ↦ fderiv ℝ f x v * fderiv ℝ g x w) U volume := by
    apply Integrable.integrableOn
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
    · refine ContinuousOn.integrableOn_compact hc.isCompact ?_
      have hd : ContinuousOn (fderiv ℝ f) (tsupport g) := by
        intro x hx
        exact ((hf.contDiffAt (ho.mem_nhds (hs hx))).fderiv_right
          (m := 0) (by simp)).continuousAt.continuousWithinAt
      exact (hd.clm_apply (continuousOn_const (c := v))).mul
        ((hg.continuous_fderiv one_ne_zero).continuousOn.clm_apply (continuousOn_const (c := w)))
    intro x hx
    by_contra h
    exact hx (by simp only [fderiv_of_notMem_tsupport ℝ h, zero_apply, mul_zero])
  rw [integral_sub (hi a b) (hi b a), integral_fderiv_mul_swap ho hf hg hc hs a b, sub_self]

assert_no_sorry KAWA.Elliptic.integral_fderiv_mul_swap
#print axioms KAWA.Elliptic.integral_fderiv_mul_swap

end KAWA.Elliptic
