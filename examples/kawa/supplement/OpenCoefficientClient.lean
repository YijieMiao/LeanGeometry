module

import OpenCoefficient
import Mathlib.Util.AssertNoSorry

/-!
# Clients of the open-domain principal estimates
-/

namespace KAWA.OpenDomain.CoefficientClient
open Matrix Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ComplexOrder NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ

assert_no_sorry exists_compact_principal
#print axioms exists_compact_principal
assert_no_sorry principal_parabolic_of_comparison
#print axioms principal_parabolic_of_comparison
assert_no_sorry principal_on_shifted_cylinder
#print axioms principal_on_shifted_cylinder

example [DecidableEq ι] (L : EU ≃L[ℝ] V) (B : ℝ) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
      ∀ G : Mat, G.PosDef → ‖G‖ ≤ B → ‖G⁻¹‖ ≤ B → complexHeatMatrix L G ∈ K :=
  exists_compact_principal L B

example (A : ParabolicPoint EU → M) {K : Set M}
    (hK : ∀ a ∈ K, a.PosDef) {o x : EU} {r ε s : ℝ} {τ : ℝ≥0∞} {R T D : ℝ≥0}
    (hA : MapsTo A (parabolicCylinder {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r)) K)
    (hl : LipschitzOnWith D A (parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
      (Metric.closedBall o r)))
    (hε : 0 ≤ ε) (hs : ε ≤ s) (ht : ENNReal.ofReal (s + T) < τ)
    (hx : Metric.closedBall x (R : ℝ) ⊆ Metric.closedBall o r) :
    let a := fun t y ↦ A (parabolicPoint (s + t) y)
    a 0 x ∈ K ∧ (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) ∧
      ∀ i j, LipschitzOnWith D (fun p : ParabolicPoint EU ↦ a p.time p.space i j)
        (cylinder x R T) :=
  principal_on_shifted_cylinder A hK hA hl hε hs ht hx

variable [DecidableEq ι] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {b : ↥(closedForms n X)}

example (hb : IsKahler b)
    {U : Set X} (hu : IsOpen U) (e : Chart n X) (L : EU ≃L[ℝ] V) (o : EU)
    {r R : ℝ} (hr : r < R) (hs : MapsTo L (Metric.closedBall o R) e.val.target)
    (hin : ∀ y ∈ Metric.closedBall o R, e.val.symm (L y) ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ K : Set M, IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
      ∃ C : ℝ → ℝ≥0, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ≥0,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      let G := fun p : ParabolicPoint EU ↦ metricMatrix (w p.time) e (L p.space)
      let A := fun p ↦ complexHeatMatrix L (G p)
      let Q := fun ε : ℝ ↦ parabolicCylinder {t : ℝ | ε ≤ t ∧ ENNReal.ofReal t < τ}
        (Metric.closedBall o r)
      MapsTo A (Q 0) K ∧
      (LipschitzOnWith C₀ (fun p ↦ (G p)⁻¹) (Q 0) ∧ LipschitzOnWith C₀ A (Q 0)) ∧
      ∀ ε : ℝ, 0 < ε → LipschitzOnWith (C ε) (fun p ↦ (G p)⁻¹) (Q ε) ∧
        LipschitzOnWith (C ε) A (Q ε) :=
  principal_parabolic_of_comparison hb hu e L o hr hs hin hN

end KAWA.OpenDomain.CoefficientClient
