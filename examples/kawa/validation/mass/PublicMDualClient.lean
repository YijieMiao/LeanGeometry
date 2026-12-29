module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # A common correction preserving a lower bound on bounded positive tests -/

namespace KAWA.Mass

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (s : PointedCone ℝ E) (D : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] ℝ)

example (hmajor : ∀ y : E, ∃ x : E, D x = 0 ∧ x + y ∈ s)
    (h : ∀ x ∈ s, D x = 0 → 0 ≤ A x) :
    ∃ u : F →ₗ[ℝ] ℝ, ∀ x ∈ s, 0 ≤ A x + u (D x) :=
  exists_positive_transpose s D A hmajor h

example (e : E) (he : D e = 0) (hes : e ∈ s)
    (h : ∀ x ∈ s, D x = 0 → 0 ≤ A x) :
    ∃ u : F →ₗ[ℝ] ℝ, ∀ x ∈ s, (∃ c : ℝ, c • e - x ∈ s) → 0 ≤ A x + u (D x) :=
  exists_bounded_transpose s D A e he hes h

example (e : E) (he : D e = 0) (hes : e ∈ s) (B : E →ₗ[ℝ] ℝ) (ε : ℝ)
    (h : ∀ x ∈ s, D x = 0 → ε * B x ≤ A x) :
    ∃ u : F →ₗ[ℝ] ℝ, ∀ x ∈ s, ∀ c : ℝ, c • e - x ∈ s → ε * B x ≤ A x + u (D x) := by
  obtain ⟨u, hu⟩ := exists_bounded_transpose s D (A - ε • B) e he hes
    (fun x hx hD => sub_nonneg.mpr (h x hx hD))
  refine ⟨u, fun x hx c hc => ?_⟩
  have h' : 0 ≤ A x - ε * B x + u (D x) := hu x hx ⟨c, hc⟩
  rw [sub_add_eq_add_sub, sub_nonneg] at h'
  exact h'

assert_no_sorry exists_positive_transpose
assert_no_sorry exists_bounded_transpose

end KAWA.Mass
