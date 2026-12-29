module

import KAWAMass

import Mathlib.Util.AssertNoSorry

/-! Literal independent uses of the four endpoints. -/
noncomputable section
namespace IndependentMassFinalCalls
open KAWA KAWA.Mass MeasureTheory Filter Set
open scoped Topology Distributions Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

-- The derivative identification does not assume positivity of a.
example [NeZero n] (hp : IsKahler p) (P : Polynomial ℝ)
    (hP : ∀ s : ℝ, P.eval s = topPowerIntegral hp (a + s • p))
    (S : Finset (Fin n)) (hS : S.card = n - 1) :
    P.derivative.eval 0 = (n : ℝ) * mixedPowerIntegral hp a S :=
  derivative_eq_mixed hp hP hS

-- The mixed ratio is outside all test quantifiers.
example [Nonempty X] [NeZero n] (hp : IsKahler p) (ha : IsNef n X (classOf n X a))
    (hv : 0 < topPowerIntegral hp a)
    (solve : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : SmoothR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ), IsKahler q ∧
        classOf n X q = classOf n X b ∧ 0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x)
    (S : Finset (Fin n)) (hS : S.card = n - 1) :
    let m := mixedPowerIntegral hp a S
    let c := topPowerIntegral hp a / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ ∃ u : (SmoothR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ,
      ∀ L ∈ tests n X, c * pair hp L p ≤ pair hp L a + u ((pair hp L).comp (ddC n X)) :=
  mixed_ratio_pairing hp ha hv solve hS

-- The same scalar functional on smooth densities accounts for every
-- ordered pair of directions on the preferred cover.
example (hp : IsKahler p) (u : (SmoothR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ L ∈ tests n X, 0 ≤ action hp a u L)
    (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (v w : V) :
    (chartCurrent hp (achart V x) (action hp a u) h).act φ ![v,w] =
      (∫ z, φ z * a.val (achart V x) z ![v,w] ∂coordHaar n) +
        u (smoothDensity hp (pushTest hp (achart V x) (leviTest φ v w))) :=
  chartCurrent_global_potential hp a u h x φ v w

-- One sequence works for all compactly supported coefficients in K.
example (hp : IsKahler p) (u : (SmoothR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ L ∈ tests n X, 0 ≤ action hp a u L)
    (c : ℝ) (hc : ∀ L ∈ tests n X, c * pair hp L p ≤ action hp a u L)
    (x : X) (K : Set V) (hK : IsCompact K) (hΩ : K ⊆ (achart V x).val.target) :
    ∃ F : ℕ → V → (V [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ i, ∀ z ∈ (achart V x).val.target, ContDiffAt ℝ ∞ (F i) z) ∧
      (∀ i, ∀ z ∈ (achart V x).val.target, ∀ v w,
        F i z ![Complex.I • v, Complex.I • w] = F i z ![v,w]) ∧
      (∀ i, ∀ z ∈ K, extDeriv (F i) z = 0) ∧
      (∀ i, ∀ z ∈ (achart V x).val.target, ∀ v,
        c * p.val (achart V x) z ![v, Complex.I • v] ≤ F i z ![v, Complex.I • v]) ∧
      ∀ φ : 𝓓(domain (achart V x), ℝ), tsupport φ ⊆ K → ∀ v : Fin 2 → V,
        Tendsto (fun i => ∫ z, φ z * F i z v ∂coordHaar n) atTop
          (𝓝 ((chartCurrent hp (achart V x) (action hp a u) h).act φ v)) :=
  exists_chart_regularization hp a u h c hc x hK hΩ

example (hp : IsKahler p) (e : Chart n X) (K : Set V)
    (hK : IsCompact K) (hΩ : K ⊆ e.val.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ p.val e z ![v, Complex.I • v] :=
  exists_coercive hp e hK hΩ

assert_no_sorry KAWA.Mass.derivative_eq_mixed
assert_no_sorry KAWA.Mass.mixed_ratio_pairing
assert_no_sorry KAWA.Mass.potential_trace_measure
assert_no_sorry KAWA.Mass.chartCurrent_global_potential
assert_no_sorry KAWA.Mass.exists_chart_regularization
assert_no_sorry KAWA.Mass.exists_coercive

end IndependentMassFinalCalls
