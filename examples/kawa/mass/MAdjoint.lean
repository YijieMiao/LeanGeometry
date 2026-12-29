module

public import MAction
import LeanGeometry.Geometry.Kahler.GreenIdentity

/-!
# Green's identity for the transpose of a weighted trace test

The complex Laplacian already has the normalization of the trace of
`ddC`. The transposed test is therefore represented by the same operator
applied to its smooth weight.
-/

public section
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

/-- Green's second identity expressed with the trace of the complex Hessian. -/
theorem integral_mul_trace_ddC_comm (hp : IsKahler p) (f g : FunR) :
    (∫ x, f x * metricTrace hp (ddC n X g) x ∂μ(hp)) =
      ∫ x, g x * metricTrace hp (ddC n X f) x ∂μ(hp) :=
  integral_mul_complexLaplacian_comm hp f g

/-- The transpose differentiates the weight in the reference volume pairing. -/
theorem transpose_weight_trace (hp : IsKahler p) (f g : FunR) :
    transpose hp (weight (metricTrace hp) f) g =
      ∫ x, g x * metricTrace hp (ddC n X f) x ∂μ(hp) :=
  integral_mul_trace_ddC_comm hp f g

theorem transpose_weight_trace_comm (hp : IsKahler p) (f g : FunR) :
    transpose hp (weight (metricTrace hp) f) g =
      transpose hp (weight (metricTrace hp) g) f :=
  transpose_weight_trace hp f g

end KAWA.Mass
