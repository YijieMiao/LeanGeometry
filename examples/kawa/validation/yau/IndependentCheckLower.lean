module

import KAWAYau

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Yau KAWA.Mass
open DifferentialGeometry MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
attribute [local instance] realEuclideanModel_manifold

example {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) (u : ℕ → X → ℝ) (f : X → ℝ)
    (hc : ∀ i, Continuous (u i)) (hf : Continuous f)
    (ht : TendstoUniformly u f atTop) (hmax : ∀ᶠ y in 𝓝[≠] x, f y < f x) :
    ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧ ∀ᶠ i in atTop, IsLocalMax (u i) (v i) :=
  strict_max_limit x u f hc hf ht hmax

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {p q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Sm" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (a : ↥(closedForms n X)) (e : Chart n X) (x : X)
    (hx : x ∈ e.val.source) (h : (metricMatrix a e (e.val x)).PosDef) :
    ∀ᶠ y in 𝓝 x, (metricMatrix a e (e.val y)).PosDef :=
  positive_near a e hx h

example (hp : IsKahler p) (u : ℕ → Sm) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop) (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : Sm) (x : X) (hx : ∀ᶠ y in 𝓝[≠] x, g y - f y < g x - f x)
    (hpos : ∀ᶠ y in 𝓝 x, (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x y)).PosDef) :
    relativeDet hp (p + ddC n X g) x ≤ D x :=
  strict_lower hp u f hf ht D hd g x hx hpos

example (hp : IsKahler p) (u : ℕ → Sm) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop) (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : Sm) (x : X) (hx : IsLocalMin (fun y ↦ f y - g y) x)
    (hpos : (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)).PosDef) :
    relativeDet hp (p + ddC n X g) x ≤ D x :=
  uniform_lower hp u f hf ht D hd g x hx hpos

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : Sm) (x₀ : X)
    (s k : ℕ → ℝ) (u : ℕ → Sm) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    (r : ℝ) (hr : Tendsto s atTop (𝓝 r)) :
    ∃ (b δ : ℝ) (f : X → ℝ) (φ : ℕ → ℕ), 0 < b ∧ 0 < δ ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = (∫ _ : X, (1 : ℝ) ∂μ(hp)) ∧
      Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop ∧
      (∀ (g : Sm) (x : X), IsLocalMax (fun y ↦ f y - g y) x →
        b * Real.exp (r * F x) ≤ relativeDet hp (p + ddC n X g) x ∧
        δ • metricMatrix p (achart V x) (chartAt V x x) ≤
          metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)) ∧
      ∀ (g : Sm) (x : X), IsLocalMin (fun y ↦ f y - g y) x →
        (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x)).PosDef →
        relativeDet hp (p + ddC n X g) x ≤ b * Real.exp (r * F x) :=
  path_test_limit hp F x₀ s k u hs hk hu hq he hr
assert_no_sorry KAWA.Yau.strict_lower
#print axioms KAWA.Yau.strict_lower
assert_no_sorry KAWA.Yau.positive_near
#print axioms KAWA.Yau.positive_near
assert_no_sorry KAWA.Yau.uniform_lower
#print axioms KAWA.Yau.uniform_lower
assert_no_sorry KAWA.Yau.path_test_limit
#print axioms KAWA.Yau.path_test_limit
