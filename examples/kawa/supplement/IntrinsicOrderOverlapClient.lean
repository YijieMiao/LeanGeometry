module

public import IntrinsicOrderOverlap
import Mathlib.Util.AssertNoSorry

/-!
# Independent tests of coordinate change laws on open manifolds
-/

public section
namespace KAWA.IntrinsicOrderOverlapClient
open Set Function RealChart
open scoped Manifold ContDiff Topology

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → E} {x : E} {m : ℕ}
local notation "T(" k ")" => (E [×k]→L[ℝ] ℝ)
local notation "G" => (E →L[ℝ] E →L[ℝ] E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

example {F H : E → T(m)} (hφ : ContDiffAt ℝ ∞ φ x) (hH : DifferentiableAt ℝ H (φ x))
    (he : ∀ᶠ z in 𝓝 x, ∀ w, F z w = H (φ z) (fderiv ℝ φ z ∘ w)) (v : E) (w : Fin m → E) :
    fderiv ℝ F x v w = fderiv ℝ H (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x ∘ w) +
      ∑ i, H (φ x) (update (fderiv ℝ φ x ∘ w) i (fderiv ℝ (fderiv ℝ φ) x v (w i))) :=
  fderiv_pullback hφ hH he v w

example {g b : E → Bilin} (hφ : ContDiffAt ℝ ∞ φ x)
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b (φ x))
    (he : ∀ᶠ z in 𝓝 x, ∀ v w, g z v w = b (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w))
    (u v w : E) :
    let A := fderiv ℝ φ x
    let H := fderiv ℝ (fderiv ℝ φ) x
    fderiv ℝ g x u v w = fderiv ℝ b (φ x) (A u) (A v) (A w) +
      b (φ x) (H u v) (A w) + b (φ x) (A v) (H u w) :=
  fderiv_pullback_metric hφ hg hb he u v w

example {F H : E → T(m)} {Γ Δ : E → G} (hφ : ContDiffAt ℝ ∞ φ x)
    (hH : DifferentiableAt ℝ H (φ x))
    (he : ∀ᶠ z in 𝓝 x, ∀ w, F z w = H (φ z) (fderiv ℝ φ z ∘ w))
    (hΓ : ∀ u v, fderiv ℝ φ x (Γ x u v) = fderiv ℝ (fderiv ℝ φ) x u v +
      Δ (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v)) (w : Fin (m+1) → E) :
    covariantDeriv Γ F x w = covariantDeriv Δ H (φ x) (fderiv ℝ φ x ∘ w) :=
  covariantDeriv_change hφ hH he hΓ w

variable [FiniteDimensional ℝ E]

example {g b : E → Bilin} (hφ : ContDiffAt ℝ ∞ φ x) (hs : Surjective (fderiv ℝ φ x))
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b (φ x))
    (hp : ∀ v ≠ 0, 0 < g x v v) (hq : ∀ v ≠ 0, 0 < b (φ x) v v)
    (h : ∀ v w, b (φ x) v w = b (φ x) w v)
    (he : ∀ᶠ z in 𝓝 x, ∀ v w, g z v w = b (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w))
    (u v : E) :
    fderiv ℝ φ x (christoffel g x u v) = fderiv ℝ (fderiv ℝ φ) x u v +
      christoffel b (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) :=
  christoffel_change hφ hs hg hb hp hq h he u v

example {U V : Set E} {g b : E → Bilin} {F H : E → T(m)}
    (ho : IsOpen U) (ho' : IsOpen V) (ht : MapsTo φ U V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hs : ∀ z ∈ U, Surjective (fderiv ℝ φ z))
    (hg : ContDiffOn ℝ ∞ g U) (hb : ContDiffOn ℝ ∞ b V)
    (hp : ∀ z ∈ U, ∀ v ≠ 0, 0 < g z v v) (hq : ∀ y ∈ V, ∀ v ≠ 0, 0 < b y v v)
    (h : ∀ y ∈ V, ∀ v w, b y v w = b y w v)
    (he : ∀ z ∈ U, ∀ v w, g z v w = b (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w))
    (hH : ContDiffOn ℝ ∞ H V) (hF : ∀ z ∈ U, ∀ w, F z w = H (φ z) (fderiv ℝ φ z ∘ w))
    (k : ℕ) : ∀ z ∈ U, ∀ w, covariantJet (christoffel g) F k z w =
      covariantJet (christoffel b) H k (φ z) (fderiv ℝ φ z ∘ w) :=
  covariantJet_change ho ho' ht hφ hs hg hb hp hq h he hH hF k

example {a b : Bilin} {F H : T(m)} {A : E →L[ℝ] E} (hs : Surjective A)
    (h : ∀ v w, a v w = a w v) (hp : ∀ v ≠ 0, 0 < a v v) (hq : ∀ v ≠ 0, 0 < b v v)
    (he : ∀ v w, a v w = b (A v) (A w)) (hF : ∀ w, F w = H (A ∘ w)) :
    metricNorm a F = metricNorm b H :=
  metricNorm_change hs h hp hq he hF

end Real

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {U : Set X}
local notation "V" => (Fin n → ℂ)

example (w : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hy : e.val.symm z ∈ f.val.source) (u v : V) :
    let A := fderiv ℝ (f.val ∘ e.val.symm) z
    chartMetric w e z u v = chartMetric w f (f.val (e.val.symm z)) (A u) (A v) :=
  chartMetric_change w e f hz hy u v

example (w : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hy : e.val.symm z ∈ f.val.source) (v : Fin 2 → V) :
    chartForm w e z v =
      chartForm w f (f.val (e.val.symm z)) (fderiv ℝ (f.val ∘ e.val.symm) z ∘ v) :=
  chartForm_change w e f hz hy v

variable (g : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ a : Chart n X, ∀ z ∈ a.val.target, a.val.symm z ∈ U →
      ∀ v : Fin n → ℂ, v ≠ 0 → 0 < g.val a z ![v,Complex.I • v])

include ho hp

example (e f : Chart n X) {F H : V → V [×m]→L[ℝ] ℝ}
    (hH : ContDiffOn ℝ ∞ H f.val.target)
    (hF : ∀ z ∈ e.val.target, e.val.symm z ∈ f.val.source →
      ∀ w, F z w = H (f.val (e.val.symm z)) (fderiv ℝ (f.val ∘ e.val.symm) z ∘ w))
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (k : ℕ) :
    let P := covariantJet (christoffel (chartMetric g e)) F k (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f)) H k (f.val x)
    (∀ v, P v = Q (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ v)) ∧
      metricNorm (chartMetric g e (e.val x)) P = metricNorm (chartMetric g f (f.val x)) Q :=
  chart_covariantJet_change g ho hp e f hH hF hx he hf k

example (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (k : ℕ) :
    let P := covariantJet (christoffel (chartMetric g e)) (chartForm w e) k (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f)) (chartForm w f) k (f.val x)
    (∀ v, P v = Q (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ v)) ∧
      metricNorm (chartMetric g e (e.val x)) P = metricNorm (chartMetric g f (f.val x)) Q :=
  chartForm_covariantJet_change g ho hp w e f hx he hf k

example (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (k : ℕ) :
    let P := covariantJet (christoffel (chartMetric g e))
      (bilinearTensor V ∘ chartMetric w e) k (e.val x)
    let Q := covariantJet (christoffel (chartMetric g f))
      (bilinearTensor V ∘ chartMetric w f) k (f.val x)
    (∀ v, P v = Q (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ v)) ∧
      metricNorm (chartMetric g e (e.val x)) P = metricNorm (chartMetric g f (f.val x)) Q :=
  chartMetric_covariantJet_change g ho hp w e f hx he hf k

end KAWA.IntrinsicOrderOverlapClient

assert_no_sorry KAWA.RealChart.fderiv_pullback
#print axioms KAWA.RealChart.fderiv_pullback
assert_no_sorry KAWA.RealChart.fderiv_pullback_metric
#print axioms KAWA.RealChart.fderiv_pullback_metric
assert_no_sorry KAWA.RealChart.christoffel_change
#print axioms KAWA.RealChart.christoffel_change
assert_no_sorry KAWA.RealChart.covariantDeriv_change
#print axioms KAWA.RealChart.covariantDeriv_change
assert_no_sorry KAWA.RealChart.covariantJet_change
#print axioms KAWA.RealChart.covariantJet_change
assert_no_sorry KAWA.RealChart.metricNorm_change
#print axioms KAWA.RealChart.metricNorm_change
assert_no_sorry KAWA.RealChart.chartMetric_change
#print axioms KAWA.RealChart.chartMetric_change
assert_no_sorry KAWA.RealChart.chartForm_change
#print axioms KAWA.RealChart.chartForm_change
assert_no_sorry KAWA.RealChart.chart_covariantJet_change
#print axioms KAWA.RealChart.chart_covariantJet_change
assert_no_sorry KAWA.RealChart.chartForm_covariantJet_change
#print axioms KAWA.RealChart.chartForm_covariantJet_change
assert_no_sorry KAWA.RealChart.chartMetric_covariantJet_change
#print axioms KAWA.RealChart.chartMetric_covariantJet_change
