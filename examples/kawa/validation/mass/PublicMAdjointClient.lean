module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! # A correction vanishes on trace tests with harmonic weight -/

namespace KAWA.Mass
open MeasureTheory DifferentialGeometry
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

example (hp : IsKahler p) (f g : FunR) :
    (∫ x, f x * metricTrace hp (ddC n X g) x ∂μ(hp)) =
      ∫ x, g x * metricTrace hp (ddC n X f) x ∂μ(hp) :=
  integral_mul_trace_ddC_comm hp f g

example (hp : IsKahler p) (f g : FunR) :
    transpose hp (weight (metricTrace hp) f) g =
      ∫ x, g x * metricTrace hp (ddC n X f) x ∂μ(hp) :=
  transpose_weight_trace hp f g

example (hp : IsKahler p) (f g : FunR) :
    transpose hp (weight (metricTrace hp) f) g =
      transpose hp (weight (metricTrace hp) g) f :=
  transpose_weight_trace_comm hp f g

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (f : FunR)
    (hf : ∀ x, metricTrace hp (ddC n X f) x = 0) :
    action hp α u (weight (metricTrace hp) f) =
      pair hp (weight (metricTrace hp) f) α := by
  apply action_of_transpose_eq_zero
  refine LinearMap.ext fun g => ?_
  rw [transpose_weight_trace]
  simp only [hf, mul_zero, integral_zero, LinearMap.zero_apply]

assert_no_sorry integral_mul_trace_ddC_comm
assert_no_sorry transpose_weight_trace
assert_no_sorry transpose_weight_trace_comm

end KAWA.Mass
