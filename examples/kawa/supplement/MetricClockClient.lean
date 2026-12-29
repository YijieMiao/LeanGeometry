module

import MetricClock
import Mathlib.Util.AssertNoSorry

/-!
# Independent use of the uniform parabolic bound
-/

namespace KAWA.MetricClockClient
open Matrix Complex Set
open scoped Matrix.Norms.Elementwise ContDiff Manifold NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι

assert_no_sorry metricMatrix_parabolic_of_comparison
#print axioms metricMatrix_parabolic_of_comparison

example (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      let G := fun p : ParabolicPoint EU ↦ metricMatrix (w p.time) e (L p.space)
      LipschitzOnWith C₀ G (parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)) ∧
      ∀ ε : ℝ, 0 < ε → LipschitzOnWith (C ε) G
        (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ} (Metric.closedBall o r)) :=
  metricMatrix_parabolic_of_comparison hb hu e L o hr hs hin hN

end KAWA.MetricClockClient
