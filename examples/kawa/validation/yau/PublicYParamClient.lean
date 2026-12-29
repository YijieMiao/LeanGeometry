module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! # Simultaneous kernel smoothing and integration against test functions -/

open MeasureTheory Set KAWA.Yau
open scoped ContDiff Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]

example (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {F : X → X → ℝ} (hF : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ F.uncurry) :
    ∃ ρ : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ y, ρ y = ∫ x, F x y ∂ν) ∧
      ∀ g : X → ℝ, Continuous g → (∫ x, ∫ y, F x y * g y ∂μ ∂ν) =
        ∫ y, g y * ρ y ∂μ :=
  ⟨_, integral_contMDiff ν hF, fun _ ↦ rfl,
    fun _ hg ↦ kernel_pairing ν μ hF.continuous hg⟩

assert_no_sorry KAWA.Yau.integral_contMDiff
#print axioms KAWA.Yau.integral_contMDiff
assert_no_sorry KAWA.Yau.kernel_pairing
#print axioms KAWA.Yau.kernel_pairing
