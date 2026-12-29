module

import YDensity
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

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

example [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X)) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 < s) :
    ∃ ρ : FunR, (∀ y, ρ y = ∫ x, heatKernel (realMetric hp) s x y ∂ν) ∧
      ∀ g : FunR, (∫ x, ∫ y, heatKernel (realMetric hp) s x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp) :=
  heat_density_of_pos hp ν hs

example [NeZero n] (hp : IsKahler p) (ν : @Measure X (borel X)) [IsFiniteMeasure ν] :
    ∃ ρ : FunR, (∀ y, ρ y = ∫ x, heatKernel (realMetric hp) 1 x y ∂ν) ∧
      ∀ g : FunR, (∫ x, ∫ y, heatKernel (realMetric hp) 1 x y * g y ∂μ(hp) ∂ν) =
        ∫ y, g y * ρ y ∂μ(hp) :=
  heat_density hp ν

assert_no_sorry KAWA.Yau.heat_density_of_pos
#print axioms KAWA.Yau.heat_density_of_pos
assert_no_sorry KAWA.Yau.heat_density
#print axioms KAWA.Yau.heat_density

end KAWA.Yau
