module

import YSolveApprox
import YDistribution
import Mathlib.Util.AssertNoSorry

/-! # Arbitrary source normalization and convergence against nonsingular tests -/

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

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (f : FunR)
    (h : (∫ x, f x ∂μ(hp)) = 0) (b : ℝ) :
    ∃ u : FunR, (∫ x, u x ∂μ(hp)) = b ∧ ∀ x, metricTrace hp (ddC n X u) x = f x :=
  solve_with_mass hp f h b

example (hp : IsKahler p) (f : FunR) :
    ∃ (g : FunR) (c : ℝ), ∀ u : X → ℝ, Integrable u μ(hp) →
      (∫ x, f x * u x ∂μ(hp)) =
        (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)) + c * ∫ x, u x ∂μ(hp) :=
  test_decomposition hp f

example {ι : Type*} {l : Filter ι} (hp : IsKahler p)
    {u : X → ℝ} (hi : Integrable u μ(hp)) (v : ι → FunR)
    (hm : ∀ᶠ i in l, (∫ x, v i x ∂μ(hp)) = ∫ x, u x ∂μ(hp))
    (ht : ∀ g : FunR, Tendsto (fun i ↦ ∫ x, g x * metricTrace hp (ddC n X (v i)) x ∂μ(hp)) l
      (𝓝 (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)))) :
    ∀ f : FunR, Tendsto (fun i ↦ ∫ x, f x * v i x ∂μ(hp)) l
      (𝓝 (∫ x, f x * u x ∂μ(hp))) := weak_convergence hp hi v hm ht

assert_no_sorry test_decomposition
assert_no_sorry solve_with_mass
assert_no_sorry weak_convergence
assert_no_sorry mixed_convergence
assert_no_sorry approximate_from_densities

end KAWA.Yau
