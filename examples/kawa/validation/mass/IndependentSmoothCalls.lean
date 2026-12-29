module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! One public call from the mixed ratio to the ordinary Hessian on the smooth locus. -/
noncomputable section
namespace IndependentMassSmoothCalls

open KAWA KAWA.Mass MeasureTheory DifferentialGeometry Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  [ConnectedSpace X] [NeZero n] {p a : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "vol₀" h => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (ha : IsNef n X (classOf n X a))
    (hv : 0 < topPowerIntegral hp a)
    (solve : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : SmoothR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x) :
    let m := mixedPowerIntegral hp a (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp a / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) a ∧
      ∀ ψ : X → ℝ, Integrable ψ (vol₀ hp) →
        (∀ k : SmoothR, (∫ x, metricTrace hp (ddC n X k) x * ψ x ∂(vol₀ hp)) =
          (∫ x, k x ∂ν) - ∫ x, k x * metricTrace hp a x ∂(vol₀ hp)) →
        ∀ s : Set X, IsOpen s → ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ψ s →
          ∀ x ∈ s, ∀ v : V,
            c * p.val (achart V x) (chartAt V x x) ![v, Complex.I • v] ≤
              a.val (achart V x) (chartAt V x x) ![v, Complex.I • v] +
                extDeriv (fun y => dC (Fin n) (fderiv ℝ (ψ ∘ (chartAt V x).symm) y))
                  (chartAt V x x) ![v, Complex.I • v] := by
  obtain ⟨hm, hc, hr⟩ := ratio_realization hp ha hv solve
  exact ⟨hm, hc, smooth_locus_lower hp hr⟩

assert_no_sorry KAWA.Mass.ratio_realization
assert_no_sorry KAWA.Mass.leviTest_support
assert_no_sorry KAWA.Mass.smooth_levi_integral
assert_no_sorry KAWA.Mass.levi_of_smooth_contact
assert_no_sorry KAWA.Mass.positive_of_tests
assert_no_sorry KAWA.Mass.exists_smooth_germ
assert_no_sorry KAWA.Mass.lower_at_germ
assert_no_sorry KAWA.Mass.smooth_locus_lower

end IndependentMassSmoothCalls
