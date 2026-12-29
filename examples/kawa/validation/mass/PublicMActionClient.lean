module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # Weighted probes of a corrected action and its total trace mass -/

noncomputable section
namespace KAWA.Mass
open MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (L : Test n X) : FunR →ₗ[ℝ] Test n X := weight L

example (L : Test n X) (g : FunR) (a : ↥(closedForms n X)) :
    weight L g a = g * L a := weight_apply L g a

example (L : Test n X) : weight L 1 = L := weight_one L

example {L : Test n X} (hL : L ∈ tests n X) {g : FunR} (hg : ∀ x, 0 ≤ g x) :
    weight L g ∈ tests n X := weight_mem hL hg

variable [T2Space X] [CompactSpace X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L)
    {L : Test n X} (hL : L ∈ tests n X) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.real univ = T L ∧
      ∀ g : FunR, T (weight L g) = ∫ x, g x ∂μ :=
  weight_measure T hT hL

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {p : ↥(closedForms n X)}
  (hp : IsKahler p) (α : ↥(closedForms n X))

example (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) : Test n X →ₗ[ℝ] ℝ := action hp α u

example (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (L : Test n X) :
    action hp α u L = pair hp L α + u (transpose hp L) :=
  action_apply hp α u L

example (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) {L : Test n X} (hL : transpose hp L = 0) :
    action hp α u L = pair hp L α :=
  action_of_transpose_eq_zero hp α u hL

example (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    action hp α u (metricTrace hp) = pair hp (metricTrace hp) α :=
  action_trace hp α u

example (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) α ∧
      ∀ g : FunR, pair hp (weight (metricTrace hp) g) α +
        u (transpose hp (weight (metricTrace hp) g)) = ∫ x, g x ∂μ := by
  obtain ⟨μ, hfin, hmass, hμ⟩ := weight_measure (action hp α u) hT (trace_test hp)
  refine ⟨μ, hfin, hmass.trans (action_trace hp α u), fun g => ?_⟩
  rw [← action_apply]
  exact hμ g

assert_no_sorry action
assert_no_sorry action_apply
assert_no_sorry action_of_transpose_eq_zero
assert_no_sorry action_trace
assert_no_sorry weight
assert_no_sorry weight_apply
assert_no_sorry weight_one
assert_no_sorry weight_mem
assert_no_sorry weight_measure

end KAWA.Mass
