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
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X))
    [IsFiniteMeasure ν] :
    ∃ ρ : ℝ → FunR, (∀ t : ℝ, 0 < t →
      (∀ x, 0 ≤ ρ t x) ∧ (∫ x, ρ t x ∂μ(hp)) = ν.real univ) ∧
      ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * ρ t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x ∂ν)) :=
  heat_approximation hp ν

-- In particular one family of smooth densities tests evaluation at a point.
example [NeZero n] (hp : IsKahler p) (z : X) :
    ∃ ρ : ℝ → FunR, (∀ t : ℝ, 0 < t →
      (∀ x, 0 ≤ ρ t x) ∧ (∫ x, ρ t x ∂μ(hp)) = 1) ∧
      ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * ρ t x ∂μ(hp)) (𝓝[>] 0) (𝓝 (g z)) := by
  simpa [Measure.real] using heat_approximation hp (Measure.dirac z)

assert_no_sorry KAWA.Yau.heat_approximation
#print axioms KAWA.Yau.heat_approximation

end KAWA.Yau
