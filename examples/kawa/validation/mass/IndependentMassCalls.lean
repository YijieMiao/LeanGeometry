module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! Independent calls for the positive test pairings in the KAWA supplement. -/

noncomputable section
namespace IndependentMassCalls

open KAWA KAWA.Mass MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p a q : ↥(closedForms n X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "vol₀" h => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)
local notation "Smooth" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

-- Unconditional on a prescribed volume solution. The correction acts on
-- all algebraic functionals and the inequality uses the actual integral.
example (hp : IsKahler p) (ha : IsNef n X (classOf n X a)) :
    ∃ u : (Smooth →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
      0 ≤ (∫ x, L a x ∂(vol₀ hp)) + u ((pair hp L).comp (ddC n X)) :=
  nef_pairing hp ha

-- The reference trace is one actual admissible test. The correction
-- vanishes on this test, so the original trace integral is nonnegative.
example (hp : IsKahler p) (ha : IsNef n X (classOf n X a)) :
    0 ≤ ∫ x, metricTrace hp a x ∂(vol₀ hp) := by
  obtain ⟨u, hu⟩ := nef_pairing hp ha
  have h := hu (metricTrace hp) (trace_test hp)
  rw [transpose_trace hp, map_zero, add_zero] at h
  exact h

-- The product estimate when a metric with the prescribed density exists.
example (hp : IsKahler p) (hq : IsKahler q) (L : Test n X) (hL : L ∈ tests n X)
    (k : ℝ) (hk : 0 < k) (he : ∀ x, relativeDet hp q x = k * L p x)
    (hpos : 0 < ∫ x, relativeDet hp q x * metricTrace hq p x ∂(vol₀ hp)) :
    (∫ x, relativeDet hp q x ∂(vol₀ hp)) * (∫ x, L p x ∂(vol₀ hp)) ≤
      (∫ x, L q x ∂(vol₀ hp)) *
        (∫ x, relativeDet hp q x * metricTrace hq p x ∂(vol₀ hp)) :=
  product_inequality hp hq hL hk he hpos

-- The uniform lower bound stays outside the quantifier over all tests.
-- The additional smooth density solver remains explicit.
example [Nonempty X] [NeZero n] (hp : IsKahler p) (ha : IsNef n X (classOf n X a))
    (hvol : 0 < topPowerIntegral hp a)
    (solve : ∀ b : ↥(closedForms n X), IsKahler b → ∀ f : Smooth,
      (∀ x, 0 < f x) → ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * f x) :
    ∃ c : ℝ, 0 < c ∧ ∃ u : (Smooth →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
      c * (∫ x, L p x ∂(vol₀ hp)) ≤
        (∫ x, L a x ∂(vol₀ hp)) + u ((pair hp L).comp (ddC n X)) :=
  strict_pairing hp ha hvol solve

assert_no_sorry KAWA.Mass.exists_positive_transpose
assert_no_sorry KAWA.Mass.exists_bounded_transpose
assert_no_sorry KAWA.Mass.trace_control
assert_no_sorry KAWA.Mass.trace_domination
assert_no_sorry KAWA.Mass.trace_majorant
assert_no_sorry KAWA.Mass.mass_bound
assert_no_sorry KAWA.Mass.transpose_trace
assert_no_sorry KAWA.Mass.lamari_pairing_iff
assert_no_sorry KAWA.Mass.nef_pairing
assert_no_sorry KAWA.Mass.exists_small_shift
assert_no_sorry KAWA.Mass.sharp_integral
assert_no_sorry KAWA.Mass.product_inequality
assert_no_sorry KAWA.Mass.positive_density_bound
assert_no_sorry KAWA.Mass.remove_trace_perturbation
assert_no_sorry KAWA.Mass.uniform_dual_estimate
assert_no_sorry KAWA.Mass.strict_pairing

end IndependentMassCalls
