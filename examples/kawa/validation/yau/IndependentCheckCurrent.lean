module

import KAWAYau

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass KAWA.Yau DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Distributions
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p α : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Sm" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (t : ℝ) (h : HasGlobalPotential hp α t) :
    ∃ (ψ : X → WithBot ℝ) (ν : Measure X)
      (T : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
      UpperSemicontinuous ψ ∧ (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧
      Integrable (fun x ↦ (ψ x).unbotD 0) μ(hp) ∧
      IsFiniteMeasure ν ∧ ν.real univ = (∫ x, metricTrace hp α x ∂μ(hp)) ∧
      (∀ g : Sm, (∫ x, complexLaplacian hp g x * (ψ x).unbotD 0 ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp)) ∧
      (∀ a, (T a).IsClosed) ∧
      (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v w : V),
        (T a).act φ ![v,w] = (∫ z, φ z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
          (∫ x, pushTest hp (achart V a) (leviTest φ v w) x * (ψ x).unbotD 0 ∂μ(hp))) ∧
      (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
        t * (∫ z, φ z * p.val (achart V a) z ![v,Complex.I • v] ∂coordHaar n) ≤
          (T a).act φ ![v,Complex.I • v]) := by
  obtain ⟨ψ, ν, T, hu, hf, hi, hν, hm, he, _, hc, hφ, hpos, _⟩ := h
  exact ⟨ψ, ν, T, hu, hf, hi, hν, hm, he, hc, hφ, hpos⟩
