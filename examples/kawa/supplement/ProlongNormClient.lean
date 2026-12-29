module

import ProlongNorm
import Mathlib.Util.AssertNoSorry

/-!
# Recovering a uniform higher derivative estimate from a prolonged system
-/

namespace KAWA.ProlongNormClient
open Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

assert_no_sorry norm_iteratedFDeriv_succ_le_pair
#print axioms norm_iteratedFDeriv_succ_le_pair

example {f : E → F} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ≤
      ‖iteratedFDeriv ℝ j (fun z ↦ (f z, fderiv ℝ f z)) x‖ :=
  norm_iteratedFDeriv_succ_le_pair hU hx hf j

example {u : ℝ → E → F} {J : Set ℝ} {K U : Set E}
    (hU : IsOpen U) (hK : K ⊆ U) (hu : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) U)
    (j : ℕ) (C : ℝ)
    (hv : ∀ t ∈ J, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun z ↦ (u t z, fderiv ℝ (u t) z)) x‖ ≤ C) :
    ∀ t ∈ J, ∀ x ∈ K, ‖iteratedFDeriv ℝ (j+1) (u t) x‖ ≤ C :=
  fun t ht x hx ↦ (norm_iteratedFDeriv_succ_le_pair hU (hK hx) (hu t ht) j).trans (hv t ht x hx)

end KAWA.ProlongNormClient
