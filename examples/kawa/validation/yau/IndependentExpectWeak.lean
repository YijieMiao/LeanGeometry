module

import KAWAYau

import Mathlib.Util.AssertNoSorry

open KAWA DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {p : ↥(closedForms n X)}
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (ν : Measure X) [IsFiniteMeasure ν] (a : Sm)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) :
    ∃ (u : X → ℝ) (ψ : X → WithBot ℝ), Integrable u μ(hp) ∧
      UpperSemicontinuous ψ ∧ (∀ᵐ x ∂μ(hp), ψ x = ↑(u x)) ∧
      ∀ g : Sm, (∫ x, u x * complexLaplacian hp g x ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) :=
  KAWA.Yau.weak_poisson hp ν a hm

assert_no_sorry KAWA.Yau.weak_poisson
#print axioms KAWA.Yau.weak_poisson
