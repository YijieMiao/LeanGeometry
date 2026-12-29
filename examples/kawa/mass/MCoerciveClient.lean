module

import MCoercive
import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass Set Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

assert_no_sorry KAWA.Mass.exists_coercive

example (hp : IsKahler p) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ p.val e z ![v, I • v] :=
  exists_coercive hp e hK hs

-- The same lower bound applies to every nonnegative test weight.
example (hp : IsKahler p) (e : Chart n X) {K : Set V}
    (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : V → ℝ, (∀ z, 0 ≤ φ z) → ∀ z ∈ K, ∀ v : V,
      c * ‖v‖ ^ 2 * φ z ≤ φ z * p.val e z ![v, I • v] := by
  obtain ⟨c, hc, h⟩ := exists_coercive hp e hK hs
  refine ⟨c, hc, fun φ hφ z hz v ↦ ?_⟩
  rw [mul_comm _ (φ z)]
  exact mul_le_mul_of_nonneg_left (h z hz v) (hφ z)

#print axioms KAWA.Mass.exists_coercive
