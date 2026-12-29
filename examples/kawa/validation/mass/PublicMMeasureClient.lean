module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # A normalized positive functional is integration against a probability measure -/

namespace KAWA.Mass
open MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (L : FunR →ₗ[ℝ] ℝ) (h : ∀ g : FunR, (∀ x, 0 ≤ g x) → 0 ≤ L g) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ g : FunR, L g = ∫ x, g x ∂μ :=
  smooth_measure L h

example (L : FunR →ₗ[ℝ] ℝ) (h : ∀ g : FunR, (∀ x, 0 ≤ g x) → 0 ≤ L g)
    (h1 : L 1 = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ g : FunR, L g = ∫ x, g x ∂μ := by
  obtain ⟨μ, _, hμ⟩ := smooth_measure L h
  refine ⟨μ, ?_, hμ⟩
  rw [isProbabilityMeasure_iff_real]
  have he : L 1 = ∫ _ : X, (1 : ℝ) ∂μ := hμ 1
  rw [integral_const, smul_eq_mul, mul_one] at he
  exact he.symm.trans h1

assert_no_sorry smooth_measure

end KAWA.Mass
