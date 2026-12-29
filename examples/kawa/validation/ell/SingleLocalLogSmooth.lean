module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Smooth local corrections and smoothness of pointwise path limits -/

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

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (F : FunR) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ (u : FunR) (c : ℝ), ∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix p j z + chartLevi u j z).PosDef ∧
      Real.log ((metricMatrix p j z + chartLevi u j z).det.re /
        (metricMatrix p j z).det.re) = r * F (j.val.symm z) - c :=
  local_log_smooth hp F

assert_no_sorry KAWA.Elliptic.local_log_smooth
#print axioms KAWA.Elliptic.local_log_smooth

end KAWA.Elliptic
