module

import OpenSubset
import OpenChart
import Mathlib.Util.AssertNoSorry

/-! The equation and local metric hypotheses are spelled out at the call site. -/

namespace KAWA.OpenDomain
open Complex Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} (U : Opens X) [Nonempty U]
local notation "V" => (Fin n → ℂ)

assert_no_sorry first_bound_on_open
assert_no_sorry chart_derivative_bound_of_comparison
#print axioms first_bound_on_open
#print axioms chart_derivative_bound_of_comparison

example (hb : KAWA.IsKahler b) {K : Set X}
    (hk : IsCompact K) (hku : K ⊆ U) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n U), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n U)),
      (∀ S : ℝ, 0 < S → ENNReal.ofReal S ≤ τ →
        SmoothMetricFamily w S ∧ w 0 = w₀ ∧
        ∃ hp : ∀ t ∈ Ico (0 : ℝ) S, IsKahler (w t),
          ∀ t (ht : t ∈ Ico (0 : ℝ) S) (e : Chart n U) z, z ∈ e.val.target →
            HasDerivWithinAt (fun s ↦ (w s).val e z)
              (-(ricciForm (w t) (hp t ht)).val e z) (Ico (0 : ℝ) S) t) →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n U) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * (restrictForm U b).val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * (restrictForm U b).val e z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x : U, x.val ∈ K →
        backgroundFirstNorm (restrictForm U b) (w t) x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → backgroundFirstNorm (restrictForm U b) (w t) x ≤ C ε) :=
  first_bound_on_open U hb hk hku hN

end KAWA.OpenDomain
