module

import KAWAMass

import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

assert_no_sorry KAWA.Mass.exists_small_shift

example (hp : IsKahler p) (h : 0 < topPowerIntegral hp α) :
    ∃ t : ℝ, 0 < t ∧ ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
      classOf n X q = classOf n X (α + t • p) →
      (2 * t) * (∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp)) <
        ∫ x, relativeDet hp q x ∂μ(hp) :=
  KAWA.Mass.exists_small_shift hp h

-- A single shift controls every smooth potential producing a positive form.
example (hp : IsKahler p) (h : 0 < topPowerIntegral hp α) :
    ∃ t : ℝ, 0 < t ∧
    ∀ (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯)
      (hq : IsKahler (α + t • p + ddC n X φ)),
      (2 * t) * (∫ x, relativeDet hp (α + t • p + ddC n X φ) x *
        metricTrace hq p x ∂μ(hp)) < ∫ x, relativeDet hp (α + t • p + ddC n X φ) x ∂μ(hp) := by
  obtain ⟨t, ht, htq⟩ := KAWA.Mass.exists_small_shift hp h
  exact ⟨t, ht, fun φ hq ↦ htq _ hq ((class_eq_iff n X _ _).mpr ⟨φ, rfl⟩)⟩

#print axioms KAWA.Mass.exists_small_shift
