module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! Independent clients for the local, coefficientwise conclusions. -/
noncomputable section
namespace IndependentMassLocalCalls
open KAWA KAWA.Mass MeasureTheory Set
open scoped Distributions Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p a : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

-- One correction for the signed exterior derivative, an arbitrary
-- overlap with both basis indices, and every smooth weight of the trace.
example (hp : IsKahler p) (ha : IsNef n X (classOf n X a)) :
    ∃ (u : (SmoothR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (h : ∀ L ∈ tests n X, 0 ≤ action hp a u L),
      (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (v : Fin 3 → V),
        ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
          (chartCurrent hp (achart V x) (action hp a u) h).act
            (TestFunction.lineDerivCLM ℝ (v i) φ) (i.removeNth v) = (0 : ℝ)) ∧
      (∀ (e f : Chart n X) (φ : 𝓓(domain e, ℝ))
        (hφ : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
        (B : Module.Basis (Fin (2*n)) ℝ V) (v w : V),
        (chartCurrent hp e (action hp a u) h).act φ ![v,w] =
          ∑ i, ∑ j, (chartCurrent hp f (action hp a u) h).act
            (changeTest hp e f φ hφ (B.coord i) (B.coord j) v w) ![B i,B j]) ∧
      ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) a ∧
        ∀ g : SmoothR, action hp a u (weight (metricTrace hp) g) = ∫ x, g x ∂μ := by
  obtain ⟨u, h, hc, hm⟩ := nef_currents hp ha
  exact ⟨u, h, fun x φ v => hc x φ v,
    fun e f φ hφ B v w => chartCurrent_overlap hp _ h e f φ hφ B v w, hm⟩

-- The same positive constant works on all preferred charts, conditional
-- on the displayed smooth volume equation.
example [Nonempty X] [NeZero n] (hp : IsKahler p) (ha : IsNef n X (classOf n X a))
    (hv : 0 < topPowerIntegral hp a)
    (solve : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : SmoothR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x) :
    ∃ c : ℝ, 0 < c ∧
      ∃ (u : (SmoothR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (h : ∀ L ∈ tests n X, 0 ≤ action hp a u L),
        (∀ L ∈ tests n X, c * pair hp L p ≤ action hp a u L) ∧
        (∀ x : X, (chartCurrent hp (achart V x) (action hp a u) h).IsClosed) ∧
        (∀ (x : X) (φ : 𝓓(domain (achart V x), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
          c * (∫ z, φ z * p.val (achart V x) z ![v, Complex.I • v] ∂coordHaar n) ≤
            (chartCurrent hp (achart V x) (action hp a u) h).act φ ![v, Complex.I • v]) ∧
        ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) a ∧
          ∀ g : SmoothR, action hp a u (weight (metricTrace hp) g) = ∫ x, g x ∂μ :=
  strict_currents hp ha hv solve

-- The chart formula uses the same volume normalization for every pair
-- of directions, including arbitrary mixed coefficients.
example (hp : IsKahler p) (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (v w : V) :
    pair hp (probePair (achart V x) v w (KAWA.Mass.normalize hp (achart V x) φ)) a =
      ∫ z, φ z * a.val (achart V x) z ![v,w] ∂coordHaar n :=
  pair_probePair hp x v w φ a

assert_no_sorry KAWA.Mass.probe_pos
assert_no_sorry KAWA.Mass.probePair_apply
assert_no_sorry KAWA.Mass.normalize_pos
assert_no_sorry KAWA.Mass.pair_probePair
assert_no_sorry KAWA.Mass.closed_test_zero
assert_no_sorry KAWA.Mass.smooth_measure
assert_no_sorry KAWA.Mass.weight_measure
assert_no_sorry KAWA.Mass.action_boundary
assert_no_sorry KAWA.Mass.current
assert_no_sorry KAWA.Mass.chartCurrent_closed
assert_no_sorry KAWA.Mass.chartCurrent_lower
assert_no_sorry KAWA.Mass.trace_measure
assert_no_sorry KAWA.Mass.nef_currents
assert_no_sorry KAWA.Mass.strict_currents
assert_no_sorry KAWA.Mass.change_probe
assert_no_sorry KAWA.Mass.chartCurrent_overlap

end IndependentMassLocalCalls
