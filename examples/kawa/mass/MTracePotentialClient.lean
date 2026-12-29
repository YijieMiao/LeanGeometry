module

import MTracePotential
import Mathlib.Util.AssertNoSorry

/-! # The same trace measure pairs correctly with every harmonic test -/

noncomputable section
namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) : FunR →ₗ[ℝ] (FunR →ₗ[ℝ] ℝ) :=
  smoothDensity hp

example (hp : IsKahler p) (f g : FunR) :
    smoothDensity hp f g = ∫ x, g x * f x ∂μ(hp) :=
  smoothDensity_apply hp f g

example (hp : IsKahler p) (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) : FunR →ₗ[ℝ] ℝ :=
  potential hp u

example (hp : IsKahler p) (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (f : FunR) :
    potential hp u f = u (smoothDensity hp f) :=
  potential_apply hp u f

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (f : FunR) :
    potential hp u (metricTrace hp (ddC n X f)) =
      action hp α u (weight (metricTrace hp) f) - pair hp (weight (metricTrace hp) f) α :=
  potential_trace_ddC hp α u f

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
      ∀ f : FunR, potential hp u (metricTrace hp (ddC n X f)) =
        (∫ x, f x ∂ν) - ∫ x, f x * metricTrace hp α x ∂μ(hp) :=
  potential_trace_measure hp α u hT

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
      ∀ f : FunR, complexLaplacian hp f = 0 →
        (∫ x, f x ∂ν) = ∫ x, f x * metricTrace hp α x ∂μ(hp) := by
  obtain ⟨ν, hfin, hmass, hν⟩ := potential_trace_measure hp α u hT
  refine ⟨ν, hfin, hmass, fun f hf => ?_⟩
  rw [complexLaplacian_eq_trace] at hf
  apply sub_eq_zero.mp
  rw [← hν f, hf, map_zero]

assert_no_sorry smoothDensity
assert_no_sorry smoothDensity_apply
assert_no_sorry potential
assert_no_sorry potential_apply
assert_no_sorry potential_trace_ddC
assert_no_sorry potential_trace_measure

end KAWA.Mass
