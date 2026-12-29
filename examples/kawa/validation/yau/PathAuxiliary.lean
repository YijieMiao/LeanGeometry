module

import KAWAYau
import Mathlib.Util.AssertNoSorry

/-! # Signature regression checks for the auxiliary results -/

section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (u : ℕ → FunR) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : FunR) (x : X) (hx : ∀ᶠ y in 𝓝[≠] x, g y - f y < g x - f x)
    (hpos : ∀ᶠ y in 𝓝 x, (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x y)).PosDef) :
    relativeDet hp (p + ddC n X g) x ≤ D x :=
  strict_lower hp u f hf ht D hd g x hx hpos
assert_no_sorry strict_lower

example (hp : IsKahler p) (u : ℕ → FunR) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (hq : ∀ i, IsKahler (p + ddC n X (u i))) (δ : ℝ)
    (hl : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (u i)) e z)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : FunR) (x : X) (hx : ∀ᶠ y in 𝓝[≠] x, f y - g y < f x - g x) :
    D x ≤ relativeDet hp (p + ddC n X g) x ∧
    δ • metricMatrix p (achart V x) (chartAt V x x) ≤
      metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) :=
  strict_upper hp u f hf ht hq δ hl D hd g x hx
assert_no_sorry strict_upper

example (p : ↥(closedForms n X)) (u g : FunR) (x : X)
    (h : IsLocalMax (⇑(u-g)) x)
    (d : Chart n X) (hx : x ∈ d.val.source) :
    metricMatrix (p + ddC n X u) d (d.val x) ≤ metricMatrix (p + ddC n X g) d (d.val x) :=
  compare_at_contact p u g x h d hx
assert_no_sorry compare_at_contact

example (hp : IsKahler p) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, δ • metricMatrix p (achart V x) (chartAt V x x) ≤
      metricMatrix q (achart V x) (chartAt V x x)) : IsKahler q :=
  kahler_of_chart_bound hp hδ h
assert_no_sorry kahler_of_chart_bound

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] in
example (g : FunR) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C :=
  bounded_smooth g
assert_no_sorry bounded_smooth

example (hp : IsKahler p) (hq : IsKahler q) (F : FunR)
    {s k : ℝ} (hk : 0 < k)
    (he : ∀ x, relativeDet hp q x = k * Real.exp (s * F x)) :
    ricciForm q hq = ricciForm p hp - s • ddC n X F :=
  ricci_path hp hq F hk he
assert_no_sorry ricci_path

example [Nonempty X] (hp : IsKahler p) (F : FunR) {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (u : FunR) (hq : IsKahler q) (hu : q = p + ddC n X u)
    {s k : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hk : 0 < k)
    (he : ∀ x, relativeDet hp q x = k * Real.exp (s * F x)) :
    |Real.log k| ≤ C ∧ ∀ x, |Real.log (relativeDet hp q x)| ≤ 2*C :=
  path_log_bound hp F hF u hq hu hs hk he
assert_no_sorry path_log_bound

example [NeZero n] [Nonempty X] (hp : IsKahler p) (F : FunR) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        IsKahler q → q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        ∀ m : ℝ, (∀ x, m ≤ u x) →
        ∀ x, metricTrace hp q x ≤ B * Real.exp (A * (u x - m)) :=
  path_trace hp F
assert_no_sorry path_trace

example [Nonempty X] (hp : IsKahler p) (F : FunR)
    (s k : ℕ → ℝ) (u : ℕ → FunR) {r : ℝ}
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hr : Tendsto s atTop (𝓝 r))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto k atTop (𝓝 b) ∧
      (∫ x, b * Real.exp (r * F x) ∂μ(hp)) = ∫ _ : X, (1:ℝ) ∂μ(hp) :=
  path_scale hp F s k u hs hr he
assert_no_sorry path_scale

example (hp : IsKahler p) (f : FunR) (D : X → ℝ) (hc : Continuous D)
    (hm : (∫ x, D x ∂μ(hp)) = ∫ _ : X, (1:ℝ) ∂μ(hp))
    (hl : ∀ x, D x ≤ relativeDet hp (p + ddC n X f) x) :
    ∀ x, relativeDet hp (p + ddC n X f) x = D x :=
  density_of_lower hp f D hc hm hl
assert_no_sorry density_of_lower

end KAWA.Yau
