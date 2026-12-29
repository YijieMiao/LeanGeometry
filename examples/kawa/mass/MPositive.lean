module

public import Mathlib.Analysis.Distribution.TestFunction
import CTRegularOrder

/-!
# Automatic continuity of positive linear functionals on test functions

On each space of tests supported in a fixed compact set, a single
nonnegative cutoff controls the functional by the zeroth seminorm.
-/

public section
namespace KAWA.Mass
open TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- A positive linear functional on smooth compactly supported real tests
is continuous for the test function topology. -/
theorem continuous_test_of_positive (L : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ φ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ φ z) → 0 ≤ L φ) : Continuous L := by
  apply (TestFunction.continuous_iff_continuous_comp L).mpr
  intro K hK
  obtain ⟨χ, δ, _, hχ, hχK⟩ := LocalRegularization.exists_cutoff K.isCompact hK
  let i : 𝓓_{K}(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.ofSupportedInCLM ℝ hK
  refine WithSeminorms.continuous_real_rng (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
    (L.comp i.toLinearMap) ⟨{0}, ⟨L χ, hl χ hχ⟩, fun φ => ?_⟩
  rw [Finset.sup_singleton]
  let C := N[ℝ]_{K, 0} φ
  have hb : 0 ≤ L (C • χ - i φ) := by
    apply hl
    intro z
    change 0 ≤ C * χ z - φ z
    rw [sub_nonneg]
    by_cases hz : z ∈ K
    · rw [hχK z (Metric.self_subset_cthickening _ hz), mul_one]
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ)
    · rw [show φ z = 0 from φ.zero_on_compl hz]
      exact mul_nonneg (apply_nonneg _ _) (hχ z)
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, mul_comm] at hb
  exact hb

end KAWA.Mass
