module

import MetricTime
import Mathlib.Util.AssertNoSorry

/-! Test the actual geometric hypotheses on a ball inside an open set. -/

noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat
local notation "Der" => SourceLinearMap V Mat
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))
local notation "H(" g "," z ")" => fderiv ℝ (fderiv ℝ g) z

variable [DecidableEq ι] [Nonempty ι]
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "PP" => ParabolicPoint EU


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

local notation "B₂" => SourceLinearMap EU D

assert_no_sorry metric_spatial_jet_bounds
#print axioms metric_spatial_jet_bounds
assert_no_sorry chart_spatial_jets_of_comparison
#print axioms chart_spatial_jets_of_comparison

example (k : ℕ) (K : Set M) (hk : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (e : Chart n X) (L : EU ≃L[ℝ] V)
    (o : EU) (r : ℝ) (B : ℝ≥0) :
    ∀ᶠ R : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∃ W : ℝ≥0, 0 < W ∧ ∀ d : ℝ≥0, ∀ b : EU → Mat,
      (∀ z ∈ Metric.closedBall o r, ContDiffAt ℝ ∞ b z) →
      ∃ C : ℝ≥0, ∀ x : EU, Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r →
      MapsTo L (Metric.closedBall x (R : ℝ)) e.val.target →
      ∀ T : ℝ≥0, 0 < T → T ≤ W → ∀ s : ℝ, 0 ≤ s →
      ∀ (w₀ : ↥(closedForms n X)) (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlowOn w₀ w τ → ENNReal.ofReal (s+T) < τ →
      let G := fun t ↦ metricMatrix (w (s+t)) e ∘ L
      LowerFields L K B (cylinder x R T) G →
      (d = 0 → ∀ z ∈ Metric.closedBall x (R : ℝ), G 0 z = b z) →
      ∀ t : ℝ, d ≤ t → t ≤ T → ∀ j ≤ k, ‖iteratedFDeriv ℝ j (G t) x‖ ≤ C :=
  metric_spatial_jet_bounds k K hk hK e L o r B

variable [SigmaCompactSpace X] {b : ↥(closedForms n X)}

example (k : ℕ) (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ Metric.closedBall o r, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ t →
          ‖iteratedFDeriv ℝ j (metricMatrix (w t) e ∘ L) x‖ ≤ C ε :=
  chart_spatial_jets_of_comparison k hb hu e L o hr hs hin hN

end KAWA.OpenDomain
