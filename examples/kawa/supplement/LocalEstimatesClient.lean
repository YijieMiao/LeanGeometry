module

import LocalEstimates
import Mathlib.Util.AssertNoSorry

/-! The equation and local metric hypotheses are spelled out at the call site. -/

namespace KAWA.OpenDomain
open Complex Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} (U : Opens X) [Nonempty U]
local notation "V" => (Fin n → ℂ)

assert_no_sorry local_derivative_estimates
#print axioms local_derivative_estimates

example (hb : KAWA.IsKahler b) {K : Set X} (hk : IsCompact K) (hi : K ⊆ U)
    {k : ℕ} (hk' : 1 ≤ k) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n U), IsKahler w₀ → ∃ A : ℝ,
      ∀ T : ℝ≥0∞, 0 < T → ∀ w : ℝ → ↥(closedForms n U),
      (∀ S : ℝ, 0 < S → ENNReal.ofReal S ≤ T →
        SmoothMetricFamily w S ∧ w 0 = w₀ ∧
        ∃ hp : ∀ t ∈ Ico (0 : ℝ) S, IsKahler (w t),
          ∀ t (ht : t ∈ Ico (0 : ℝ) S) (e : Chart n U) z, z ∈ e.val.target →
            HasDerivWithinAt (fun s ↦ (w s).val e z)
              (-(ricciForm (w t) (hp t ht)).val e z) (Ico (0 : ℝ) S) t) →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ∀ (e : Chart n U) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * (restrictForm U b).val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * (restrictForm U b).val e z ![v,I • v]) →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
        formCKNorm (restrictForm U b) (w t) k (Subtype.val ⁻¹' K) ≤ A) ∧
      (∀ ε : ℝ, 0 < ε → ENNReal.ofReal ε < T → ∀ t : ℝ, ε ≤ t → ENNReal.ofReal t < T →
        formCKNorm (restrictForm U b) (w t) k (Subtype.val ⁻¹' K) ≤ C ε) :=
  local_derivative_estimates U hb hk hi hk' hN

end KAWA.OpenDomain
