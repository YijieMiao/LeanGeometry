module

import MRatioMixed
import MRepresent
import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass MeasureTheory DifferentialGeometry Set
open scoped Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

assert_no_sorry KAWA.Mass.mixed_ratio_pairing
assert_no_sorry KAWA.Mass.chartCurrent_closed
assert_no_sorry KAWA.Mass.chartCurrent_lower
assert_no_sorry KAWA.Mass.trace_measure

-- One correction works simultaneously for every preferred chart.
example [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧
      ∃ (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L),
        (∀ L ∈ tests n X, t * pair hp L p ≤ action hp α u L) ∧
        (∀ a : X, (chartCurrent hp (achart V a) (action hp α u) hT).IsClosed) ∧
        (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
          t * (∫ z, φ z * p.val (achart V a) z ![v, Complex.I • v] ∂coordHaar n) ≤
            (chartCurrent hp (achart V a) (action hp α u) hT).act φ ![v, Complex.I • v]) ∧
        ∃ μ : @Measure X (borel X), IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) α ∧
          ∀ g : FunR, action hp α u (weight (metricTrace hp) g) = ∫ x, g x ∂μ := by
  intro M t
  have hs : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨hm, ht, u, hu⟩ := mixed_ratio_pairing hp ha hv hy hs
  have hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L :=
    fun L hL ↦ le_trans (mul_nonneg ht.le (integral_nonneg (test_nonneg hL hp))) (hu L hL)
  exact ⟨hm, ht, u, hT, hu, chartCurrent_closed hp α u hT,
    chartCurrent_lower hp _ hT t hu, trace_measure hp α u hT⟩
