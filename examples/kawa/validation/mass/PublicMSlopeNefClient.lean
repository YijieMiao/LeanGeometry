module

import KAWAMass

import LeanGeometry.Geometry.Kahler.NefAndBig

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

-- Nefness supplies an actual Kähler representative at the common shift.
example (hp : IsKahler p) (h : IsNefAndBig hp (classOf n X α)) :
    ∃ t : ℝ, 0 < t ∧ ∃ (q : ↥(closedForms n X)) (hq : IsKahler q),
      classOf n X q = classOf n X (α + t • p) ∧
      (2 * t) * (∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp)) <
        ∫ x, relativeDet hp q x ∂μ(hp) := by
  obtain ⟨t, ht, htq⟩ := KAWA.Mass.exists_small_shift hp ((isNefAndBig_iff hp h.1).mp h)
  have hmem : classOf n X (α + t • p) ∈ kahlerCone n X := by
    rw [map_add]
    exact nef_add_kahler n X _ _ h.1 ⟨_, hp.smul ht, rfl⟩
  obtain ⟨q, hq, hc⟩ := hmem
  exact ⟨t, ht, q, hq, hc, htq q hq hc⟩
