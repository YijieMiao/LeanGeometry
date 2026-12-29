module

import CTRegularTransitionBoundary
import CTRegularTransitionWeight
import Mathlib.Util.AssertNoSorry

/-! Applications to the branch choices in Collins–Tosatti, pp. 16–17. -/

open Filter Set Topology

namespace KAWA.CT

variable {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
  {α β : ι → ℝ} {z z' u : ι → X → ℂ} {g g' : X → ℝ} {x : X}

-- The boundary cutoff selects the second chart even at a common pole.
example (h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContinuousAt (u i) y ∧
      u i y ≠ 0 ∧ z' i y = u i y * z i y)
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hg' : ∀ᶠ y in 𝓝 x, ContinuousAt g' y)
    (hf : ∃ᶠ y in 𝓝 x, normalCrossing s α z' g' y = normalCrossing s α z g y ∧
      normalCrossing s α z g y ≠ ⊥)
    {p q : X → ℝ} (hp : ContinuousAt p x) (hq : ContinuousAt q x) (hlt : p x < q x) :
    ∀ᶠ y in 𝓝 x,
      max (normalCrossing s α z' g' y + ↑(p y)) (normalCrossing s α z g y + ↑(q y)) =
        normalCrossing s α z g y + ↑(q y) :=
  ((normalCrossing_diffAt α h hg hg').boundary hf hp hq hlt).mono
    fun _ hy ↦ max_eq_right hy

-- On the simultaneous principalization, a single neighborhood works for the
-- entire normalized family of smooth corrections.
example (β : ι → ℝ) (hα : ∀ i ∈ s, 0 < α i) (hz : ∀ i ∈ s, ContinuousAt (z i) x)
    (hx : ∃ i ∈ s, z i x = 0) (hg : ContinuousAt g x) (hg' : ContinuousAt g' x)
    (ρ : ℝ → X → ℝ) (hρ : ∀ ν y, 0 ≤ ρ ν y) :
    ∃ U ∈ 𝓝 x, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ y ∈ U,
      max (normalCrossing s α z g y) (scaledBranch ν (ρ ν y) (normalCrossing s β z g' y)) =
        scaledBranch ν (ρ ν y) (normalCrossing s β z g' y) := by
  obtain ⟨U, hU, h⟩ := normalCrossing_compare β hα hz hx hg hg'
  exact ⟨U, hU, h.mono fun ν hν y hy ↦ max_eq_right (hν y hy _ (hρ ν y)).1⟩

assert_no_sorry normalCrossing_eq_log_product
assert_no_sorry normalCrossing_units
assert_no_sorry normalCrossing_diffAt
assert_no_sorry normalCrossing_weight_eq
assert_no_sorry normalCrossing_diffAt_of_restriction
assert_no_sorry normalCrossing_compare
assert_no_sorry compare_of_principalization
assert_no_sorry exists_shift_near_boundary
assert_no_sorry exists_boundary_shift

end KAWA.CT
