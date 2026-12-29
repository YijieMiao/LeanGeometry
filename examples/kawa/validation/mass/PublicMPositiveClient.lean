module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # A positive algebraic functional defines one distribution on all test functions -/

namespace KAWA.Mass
open TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

example (L : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ φ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ φ z) → 0 ≤ L φ) : Continuous L :=
  continuous_test_of_positive L hl

example (L : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ φ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ φ z) → 0 ≤ L φ) :
    ∃ T : 𝓓(Ω, ℝ) →L[ℝ] ℝ, (∀ φ, T φ = L φ) ∧
      ∀ φ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ φ z) → 0 ≤ T φ :=
  ⟨⟨L, continuous_test_of_positive L hl⟩, fun _ => rfl, hl⟩

assert_no_sorry continuous_test_of_positive

end KAWA.Mass
