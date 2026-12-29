module

import KAWAGlue
import Mathlib.Util.AssertNoSorry

/-! # A continuous potential with exactly the common pole set -/

namespace KAWA.CT
open scoped ContDiff

example :
    ∃ (χ : ℝ → ℝ) (k : ℝ) (M : WithBot ℝ → WithBot ℝ → WithBot ℝ),
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ deriv χ x) ∧ (∀ x, deriv χ x ≤ 1) ∧
      (∀ x, 0 ≤ deriv (deriv χ) x) ∧ Continuous (Function.uncurry M) ∧
      (∀ a b, M a b = ⊥ ↔ a = ⊥ ∧ b = ⊥) ∧ (∀ a b, a ≤ M a b) ∧
      (∀ a b : ℝ, M a b = ↑(a + χ (b - a))) ∧
      (∀ (a : ℝ) (b : WithBot ℝ), b ≤ ↑a → M a b = ↑a) ∧
      (∀ (a : WithBot ℝ) (b : ℝ), a ≤ ↑(b-1) → M a b = ↑(b + k)) :=
  exists_smooth_pair

-- The same pair operation works on any two continuous potentials, without
-- requiring either of the pole sets to be disjoint or nonempty.
example {X : Type*} [TopologicalSpace X] {u v : X → WithBot ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    ∃ w : X → WithBot ℝ, Continuous w ∧ (∀ x, u x ≤ w x) ∧
      {x | w x = ⊥} = {x | u x = ⊥} ∩ {x | v x = ⊥} := by
  obtain ⟨_,_,M,_,_,_,_,hc,hp,hle,_⟩ := exists_smooth_pair
  exact ⟨fun x ↦ M (u x) (v x),hc.comp (hu.prodMk hv),fun x ↦ hle _ _,
    Set.ext fun x ↦ hp (u x) (v x)⟩

assert_no_sorry KAWA.CT.exists_smooth_pair
#print axioms KAWA.CT.exists_smooth_pair

end KAWA.CT
