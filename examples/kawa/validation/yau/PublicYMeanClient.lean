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

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : FunR, (∀ x, 0 ≤ w x) → (∃ x, w x = 1) →
      (∀ x, -D ≤ metricTrace hp (ddC n X w) x) → c ≤ ∫ x, w x ∂μ(hp) :=
  maximum_mass hp D

-- The same positive constant works for any sequence of such functions.
example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (D : ℝ)
    (w : ℕ → FunR) (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∃ x, w i x = 1)
    (ht : ∀ i x, -D ≤ metricTrace hp (ddC n X (w i)) x) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ ∫ x, w i x ∂μ(hp) := by
  obtain ⟨c, hc, h⟩ := maximum_mass hp D
  exact ⟨c, hc, fun i ↦ h _ (hw i) (h1 i) (ht i)⟩

assert_no_sorry KAWA.Yau.maximum_mass
#print axioms KAWA.Yau.maximum_mass

end KAWA.Yau
