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

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

example [NeZero n] (hp : IsKahler p) (g : FunR) (x : X) {s : ℝ} (hs : 0 < s) :
    2 * (∫ t in Ioc (0 : ℝ) s, ∫ y, heatKernel (realMetric hp) t x y *
      metricTrace hp (ddC n X g) y ∂μ(hp)) =
      (∫ y, heatKernel (realMetric hp) s x y * g y ∂μ(hp)) - g x :=
  heat_pairing_of_pos hp g x hs

example [NeZero n] (hp : IsKahler p) (g : FunR) (x : X) :
    2 * (∫ t in Ioc (0 : ℝ) 1, ∫ y, heatKernel (realMetric hp) t x y *
      metricTrace hp (ddC n X g) y ∂μ(hp)) =
      (∫ y, heatKernel (realMetric hp) 1 x y * g y ∂μ(hp)) - g x :=
  heat_pairing hp g x

assert_no_sorry KAWA.Yau.heat_pairing_of_pos
#print axioms KAWA.Yau.heat_pairing_of_pos
assert_no_sorry KAWA.Yau.heat_pairing
#print axioms KAWA.Yau.heat_pairing

end KAWA.Yau
