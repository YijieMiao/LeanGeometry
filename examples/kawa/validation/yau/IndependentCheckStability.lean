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

example (x : X) : ∃ g : Sm, g x = 0 ∧ (∀ᶠ y in 𝓝[≠] x, 0 < g y) ∧
    metricMatrix (ddC n X g) (achart V x) (chartAt V x x) = 0 :=
  flat_minimum x

example (p : ↥(closedForms n X)) (u g : Sm) (x : X)
    (h : IsLocalMax (⇑(u-g)) x) (d : Chart n X) (hx : x ∈ d.val.source) :
    metricMatrix (p + ddC n X u) d (d.val x) ≤ metricMatrix (p + ddC n X g) d (d.val x) :=
  compare_at_contact p u g x h d hx

example (hp : IsKahler p) (u : ℕ → Sm) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (hq : ∀ i, IsKahler (p + ddC n X (u i))) (δ : ℝ)
    (hl : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (u i)) e z)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : Sm) (x : X) (hx : IsLocalMax (fun y ↦ f y - g y) x) :
    D x ≤ relativeDet hp (p + ddC n X g) x ∧
    δ • metricMatrix p (achart V x) (chartAt V x x) ≤
      metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) :=
  uniform_upper hp u f hf ht hq δ hl D hd g x hx

example [Nonempty X] (hp : IsKahler p) (F : Sm) (s k : ℕ → ℝ) (u : ℕ → Sm) (r : ℝ)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hr : Tendsto s atTop (𝓝 r))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = ∫ _ : X, (1 : ℝ) ∂μ(hp) :=
  path_scale hp F s k u hs hr he

example (hp : IsKahler p) (f : Sm) (D : X → ℝ) (hc : Continuous D)
    (hm : (∫ x, D x ∂μ(hp)) = ∫ _ : X, (1 : ℝ) ∂μ(hp))
    (hl : ∀ x, D x ≤ relativeDet hp (p + ddC n X f) x) :
    ∀ x, relativeDet hp (p + ddC n X f) x = D x :=
  density_of_lower hp f D hc hm hl

example (hp : IsKahler p) (u : ℕ → Sm) (g : Sm)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) g atTop)
    (hq : ∀ i, IsKahler (p + ddC n X (u i))) (δ : ℝ) (hδ : 0 < δ)
    (hl : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (u i)) e z)
    (D : X → ℝ) (hc : Continuous D)
    (hm : (∫ x, D x ∂μ(hp)) = ∫ _ : X, (1 : ℝ) ∂μ(hp))
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x))) :
    IsKahler (p + ddC n X g) ∧ ∀ x, relativeDet hp (p + ddC n X g) x = D x :=
  smooth_uniform_solution hp u g ht hq δ hδ hl D hc hm hd

example (hp : IsKahler p) (v : ℕ → Sm) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(v i)) f atTop)
    (D : ℝ) (hb : ∀ i x, |complexLaplacian hp (v i) x| ≤ D) :
    ∀ g : Sm, |∫ x, complexLaplacian hp g x * f x ∂μ(hp)| ≤
      D * ∫ x, |g x| ∂μ(hp) :=
  weak_limit hp v f hf ht D hb

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (F : Sm) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : Sm) (q : ↥(closedForms n X)),
      IsKahler q → q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ • metricMatrix p e z ≤ metricMatrix q e z ∧
          metricMatrix q e z ≤ C • metricMatrix p e z :=
  path_matrix_equivalence hp F

example (hp : IsKahler p) (F : Sm) (s k : ℕ → ℝ) (u : ℕ → Sm)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < k i)
    (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    (r : ℝ) (hr : Tendsto s atTop (𝓝 r))
    (g : Sm) (ht : TendstoUniformly (fun i ↦ ⇑(u i)) g atTop) :
    ∃ b : ℝ, 0 < b ∧ Tendsto k atTop (𝓝 b) ∧
      IsKahler (p + ddC n X g) ∧ ∀ x, relativeDet hp (p + ddC n X g) x =
        b * Real.exp (r * F x) :=
  path_smooth_limit hp F s k u hs hk hq he hr g ht

example (hp : IsKahler p) (F : Sm) (x₀ : X) (s k : ℕ → ℝ) (u : ℕ → Sm)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x))
    (r : ℝ) (hr : Tendsto s atTop (𝓝 r)) :
    ∃ (b δ : ℝ) (f : X → ℝ) (φ : ℕ → ℕ), 0 < b ∧ 0 < δ ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = (∫ _ : X, (1 : ℝ) ∂μ(hp)) ∧
      Continuous f ∧ StrictMono φ ∧ f x₀ = 0 ∧
      TendstoUniformly (fun i ↦ ⇑(u (φ i))) f atTop ∧
      ∀ (g : Sm) (x : X), IsLocalMax (fun y ↦ f y - g y) x →
        b * Real.exp (r * F x) ≤ relativeDet hp (p + ddC n X g) x ∧
        δ • metricMatrix p (achart V x) (chartAt V x x) ≤
          metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) :=
  path_upper_limit hp F x₀ s k u hs hk hu hq he hr
assert_no_sorry KAWA.Yau.strict_max_limit
#print axioms KAWA.Yau.strict_max_limit
assert_no_sorry KAWA.Yau.flat_minimum
#print axioms KAWA.Yau.flat_minimum
assert_no_sorry KAWA.Yau.compare_at_contact
#print axioms KAWA.Yau.compare_at_contact
assert_no_sorry KAWA.Yau.strict_upper
#print axioms KAWA.Yau.strict_upper
assert_no_sorry KAWA.Yau.path_scale
#print axioms KAWA.Yau.path_scale
assert_no_sorry KAWA.Yau.density_of_lower
#print axioms KAWA.Yau.density_of_lower
assert_no_sorry KAWA.Yau.uniform_upper
#print axioms KAWA.Yau.uniform_upper
assert_no_sorry KAWA.Yau.kahler_of_chart_bound
#print axioms KAWA.Yau.kahler_of_chart_bound
assert_no_sorry KAWA.Yau.smooth_uniform_solution
#print axioms KAWA.Yau.smooth_uniform_solution
assert_no_sorry KAWA.Yau.path_smooth_limit
#print axioms KAWA.Yau.path_smooth_limit
assert_no_sorry KAWA.Yau.path_upper_limit
#print axioms KAWA.Yau.path_upper_limit
assert_no_sorry KAWA.Yau.trace_to_matrix
#print axioms KAWA.Yau.trace_to_matrix
assert_no_sorry KAWA.Yau.inverse_trace_to_matrix
#print axioms KAWA.Yau.inverse_trace_to_matrix
assert_no_sorry KAWA.Yau.path_limit
#print axioms KAWA.Yau.path_limit
assert_no_sorry KAWA.Yau.normalized_path_limit
#print axioms KAWA.Yau.normalized_path_limit
assert_no_sorry KAWA.Yau.direct_path_closure
#print axioms KAWA.Yau.direct_path_closure
assert_no_sorry KAWA.Yau.weak_limit
#print axioms KAWA.Yau.weak_limit
assert_no_sorry KAWA.Yau.path_matrix_equivalence
#print axioms KAWA.Yau.path_matrix_equivalence
assert_no_sorry KAWA.Yau.normalized_path_closure
#print axioms KAWA.Yau.normalized_path_closure
