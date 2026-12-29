module

import YCZero
import YMatrix
import Mathlib.Util.AssertNoSorry

/-! # Use the same constants on every solution of the continuity path -/

section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR) :
    ∃ O : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        IsKahler q → q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        ∀ x y, u x - u y ≤ O := path_oscillation hp F

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        ∀ hq : IsKahler q, q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        (∀ x, metricTrace hp q x ≤ C ∧ metricTrace hq p x ≤ C) ∧
        ∀ (e : Chart n X) (z : V), z ∈ e.val.target → ∀ v : V,
          q.val e z ![v,Complex.I • v] ≤ C * p.val e z ![v,Complex.I • v] ∧
          p.val e z ![v,Complex.I • v] ≤ C * q.val e z ![v,Complex.I • v] := path_equivalence hp F

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        IsKahler q → q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        ∀ (e : Chart n X) (z : V), z ∈ e.val.target →
          C⁻¹ • metricMatrix p e z ≤ metricMatrix q e z ∧
          metricMatrix q e z ≤ C • metricMatrix p e z := by
  obtain ⟨C,hC,h⟩ := path_equivalence hp F
  refine ⟨C,hC,?_⟩
  intro s hs k hk u q hq hu he e z hz
  have ht := (h s hs k hk u q hq hu he).1
  exact ⟨inverse_trace_to_matrix hp hq hC (fun x ↦ (ht x).2) e z hz,
    trace_to_matrix hp hq (fun x ↦ (ht x).1) e z hz⟩

assert_no_sorry path_oscillation
assert_no_sorry path_equivalence

end KAWA.Yau
