module

import CTRegularComplex
import Mathlib.Util.AssertNoSorry

/-! Strictly positive closed local approximants in a complex chart in arbitrary dimension. -/

open Filter Topology Set Metric TopologicalSpace MeasureTheory Complex Matrix
open scoped ContDiff Distributions ComplexOrder

namespace KAWA.LocalRegularization

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (V [⋀^Fin 2]→L[ℝ] ℝ)

example {Ω : Opens (Fin n → ℂ)} (μ : Measure V) [μ.IsAddHaarMeasure]
    (T : PositiveCurrent Ω (rotation n)) (hT : T.IsClosed)
    {x : V} {r : ℝ} (hΩ : closedBall x r ⊆ Ω) {ε : ℝ} (hε : 0 < ε)
    (hlower : ∀ v : V, ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) →
      ε * ‖v‖ ^ 2 * (∫ y, φ y ∂μ) ≤ T.act φ ![v, I • v]) :
    ∃ F : ℕ → V → W,
      (∀ i, ∀ y ∈ ball x r, ContDiffAt ℝ ∞ (F i) y ∧ extDeriv (F i) y = 0 ∧
        (∀ v : V, ε * ‖v‖ ^ 2 ≤ F i y ![v, I • v]) ∧
        ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧
          ∀ u v : V, F i y ![u, v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im) ∧
      ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ ball x r → ∀ u v : V,
        Tendsto (fun i ↦ ∫ y, φ y * F i y ![u, v] ∂μ) atTop (𝓝 (T.act φ ![u, v])) := by
  obtain ⟨F, hs, hc, ht⟩ :=
    T.exists_strict_regularization μ hT (isCompact_closedBall x r) hΩ hε hlower
  exact ⟨F, fun i y hy ↦ ⟨(hs i).contDiffAt, hc i y (ball_subset_closedBall hy)⟩,
    fun φ hφ u v ↦ ht φ (hφ.trans ball_subset_closedBall) ![u, v]⟩

assert_no_sorry contDiff_kernel
assert_no_sorry tendsto_dual_convolution
assert_no_sorry exists_extension_of_positive
assert_no_sorry PositiveCurrent.exists_coefficient_extension
assert_no_sorry PositiveCurrent.extDeriv_regularize
assert_no_sorry PositiveCurrent.exists_regularization
assert_no_sorry exists_hermitian_matrix
assert_no_sorry PositiveCurrent.exists_strict_regularization

end KAWA.LocalRegularization
