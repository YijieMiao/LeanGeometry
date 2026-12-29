import KAWAMass

open KAWA KAWA.Mass
open scoped Manifold ContDiff Distributions
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hp : IsKahler p) (e : Chart n X) (T : Test n X →ₗ[ℝ] ℝ)
    (ht : ∀ L ∈ tests n X, 0 ≤ T L) :
    Continuous (fun φ : 𝓓(domain e, ℝ) => (chartCurrent hp e T ht).act φ) ∧
    (∀ φ : 𝓓(domain e, ℝ), ∀ v w : V,
      (chartCurrent hp e T ht).act φ ![Complex.I • v,Complex.I • w] =
        (chartCurrent hp e T ht).act φ ![v,w]) ∧
    (∀ φ : 𝓓(domain e, ℝ), (∀ z, 0 ≤ φ z) → ∀ v : V,
      0 ≤ (chartCurrent hp e T ht).act φ ![v, Complex.I • v]) :=
  ⟨(chartCurrent hp e T ht).act.continuous, (chartCurrent hp e T ht).invariant,
    (chartCurrent hp e T ht).positive⟩
