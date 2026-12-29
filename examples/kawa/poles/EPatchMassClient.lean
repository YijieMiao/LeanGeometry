module

import EPatchMass
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EPatchMass -/

noncomputable section
namespace KAWA.CT
open Matrix Complex Set Filter IsManifold Function
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)

open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel m) Y (realMetric h)

example (hp : IsKahler p) (hb : IsKahler b) (f : F) {y : Y}
    (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) {U : Set X} (ho : IsOpen U)
    (hU : f y ∈ U) {D : ℝ} (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ↥(closedForms n X), IsKahler w →
      (∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ U →
        D • metricMatrix p i z ≤ metricMatrix w i z) →
      A ≤ topPowerIntegral hb (holomorphicPull f w) :=
  uniform_patch_integral hp hb f h ho hU hD

assert_no_sorry KAWA.CT.uniform_patch_integral
#print axioms KAWA.CT.uniform_patch_integral

end KAWA.CT
