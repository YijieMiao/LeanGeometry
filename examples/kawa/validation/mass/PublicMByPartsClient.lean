module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # Closed and exact two-forms tested inside the chart -/

namespace KAWA.Mass
open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E}

example (a : E → (E [⋀^Fin 2]→L[ℝ] ℝ))
    (ha : ∀ z ∈ Ω, ContDiffAt ℝ ∞ a z ∧ extDeriv a z = 0)
    (φ : 𝓓(Ω, ℝ)) (v : Fin 3 → E) :
    ∑ i : Fin 3, (-1 : ℝ) ^ i.val *
      (∫ z, (TestFunction.lineDerivCLM ℝ (v i) φ : 𝓓(Ω, ℝ)) z * a z (i.removeNth v) ∂μ) = 0 :=
  closed_test_zero μ a ha φ v

example (b : E → (E [⋀^Fin 1]→L[ℝ] ℝ)) (hb : ∀ z ∈ Ω, ContDiffAt ℝ ∞ b z)
    (φ : 𝓓(Ω, ℝ)) (v : Fin 3 → E) :
    ∑ i : Fin 3, (-1 : ℝ) ^ i.val * (∫ z,
      (TestFunction.lineDerivCLM ℝ (v i) φ : 𝓓(Ω, ℝ)) z * extDeriv b z (i.removeNth v) ∂μ) = 0 := by
  refine closed_test_zero μ (extDeriv b) (fun z hz => ?_) φ v
  refine ⟨?_, extDeriv_extDeriv_apply (hb z hz) (by simp)⟩
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
    (n := 1)).contDiff.contDiffAt.comp z ((hb z hz).fderiv_right (m := ∞) (by simp))

assert_no_sorry closed_test_zero

end KAWA.Mass
