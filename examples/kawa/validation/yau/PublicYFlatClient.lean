module

import KAWAYau

import Mathlib.Util.AssertNoSorry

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

example (x : X) :
    ∃ g : FunR, g x = 0 ∧ (∀ᶠ y in 𝓝[≠] x, 0 < g y) ∧
      metricMatrix (ddC n X g) (achart V x) (chartAt V x x) = 0 :=
  flat_minimum x

-- Strictly increase a contact test off its center, preserving value and Levi matrix.
example (x : X) (u : FunR) :
    ∃ v : FunR, v x = u x ∧ (∀ᶠ y in 𝓝[≠] x, u y < v y) ∧
      metricMatrix (ddC n X v) (achart V x) (chartAt V x x) =
        metricMatrix (ddC n X u) (achart V x) (chartAt V x x) := by
  obtain ⟨g, hx, hp, he⟩ := flat_minimum (n := n) x
  refine ⟨u + g, ?_, ?_, ?_⟩
  · change u x + g x = u x
    rw [hx, add_zero]
  · exact hp.mono fun y hy ↦ lt_add_of_pos_right (u y) hy
  · rw [map_add, metricMatrix_add, he, add_zero]

assert_no_sorry KAWA.Yau.flat_minimum
#print axioms KAWA.Yau.flat_minimum

end KAWA.Yau
