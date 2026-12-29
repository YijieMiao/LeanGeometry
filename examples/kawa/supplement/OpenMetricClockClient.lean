module

import OpenMetricClock
import Mathlib.Util.AssertNoSorry

/-!
# Independent use of the uniform parabolic bound
-/

namespace KAWA.OpenDomain.MetricClockClient
open Matrix Complex Set
open scoped Matrix.Norms.Elementwise ContDiff Manifold NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι

local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))

assert_no_sorry IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_mixed
#print axioms IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_mixed
assert_no_sorry IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_heat
#print axioms IsKahlerRicciFlow.hasDerivWithinAt_metricMatrix_heat

variable {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let g := metricMatrix (w t) e
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      ((∑ k, ∑ l, (g z)⁻¹ k l • wirtingerBar (fun y ↦ wirtinger g y d(k)) z d(l)) +
        metricHeatSource (g z) (fderiv ℝ g z)) (Ico 0 T) t :=
  hw.hasDerivWithinAt_metricMatrix_mixed ht e hz

example (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (e : Chart n X) (L : EU ≃L[ℝ] V) {x : EU} (hz : L x ∈ e.val.target) :
    let g := metricMatrix (w t) e
    let G := g (L x)
    (complexHeatMatrix L G).PosDef ∧
      HasDerivWithinAt (fun s ↦ metricMatrix (w s) e (L x))
        (matrixLap (complexHeatMatrix L G) (fderiv ℝ (fderiv ℝ (g ∘ L)) x) +
          -∑ k, ∑ l, G⁻¹ k l • (wirtingerBar g (L x) d(l) *
            (G⁻¹ * wirtinger g (L x) d(k)))) (Ico 0 T) t := by
  intro g G
  exact ⟨complexHeatMatrix_posDef L (metricMatrix_posDef (hw.2.2.choose t ht) e hz),
    hw.hasDerivWithinAt_metricMatrix_heat ht e L hz⟩

variable [SigmaCompactSpace X]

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

example (hb : IsKahler b) {U : Set X} (hu : IsOpen U) (e : Chart n X)
    (L : EU ≃L[ℝ] V) (o : EU) {r R : ℝ} (hr : r < R)
    (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ a : ↥(closedForms n X), IsKahler a →
      ∀ (τ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a v τ →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ u : V,
          N⁻¹ * b.val j z ![u,I • u] ≤ (v s).val j z ![u,I • u] ∧
          (v s).val j z ![u,I • u] ≤ N * b.val j z ![u,I • u]) →
      ∀ s t : ℝ, ε ≤ s → ε ≤ t → ENNReal.ofReal s < τ → ENNReal.ofReal t < τ →
      ∀ y ∈ Metric.closedBall o r,
        dist (metricMatrix (v t) e (L y)) (metricMatrix (v s) e (L y)) ≤
          C * Real.sqrt |t-s| := by
  obtain ⟨C,hC⟩ := metricMatrix_parabolic_of_comparison hb hu e L o hr hs hin hN
  refine ⟨C ε,?_⟩
  intro a ha τ v hv hc s t h₁ h₂ h₃ h₄ y hy
  obtain ⟨_,h⟩ := hC a ha
  have he := ((h τ v hv hc).2 ε hε).dist_le_mul (parabolicPoint t y)
    ⟨⟨h₂,h₄⟩,hy⟩ (parabolicPoint s y) ⟨⟨h₁,h₃⟩,hy⟩
  rw [dist_parabolicPoint,dist_self, ← Real.sqrt_eq_rpow, max_eq_left (Real.sqrt_nonneg _)] at he
  exact he

end KAWA.OpenDomain.MetricClockClient
