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

example (hp : IsKahler p) :
    ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (h : FunR),
      (∫ x, (Real.exp (h x) - 1) ∂μ(hb)) = 0 →
      ∃! φ : FunR, sSup (Set.range ⇑φ) = 0 ∧ IsKahler (b + ddC n X φ) ∧
        ∀ x, relativeDet hb (b + ddC n X φ) x = Real.exp (h x) :=
  KAWA.Elliptic.normalized_volume hp

assert_no_sorry KAWA.Elliptic.normalized_volume
#print axioms KAWA.Elliptic.normalized_volume

end KAWA.Elliptic
