module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Public uses of the smooth volume equation and the strict ratio -/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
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

open scoped Distributions
variable [NeZero n] [ConnectedSpace X]

variable (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
include ha hv

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ HasLocalRealization hp α c :=
  KAWA.Elliptic.ratio_realization hp ha hv

assert_no_sorry KAWA.Elliptic.ratio_realization
#print axioms KAWA.Elliptic.ratio_realization

end KAWA.Elliptic
