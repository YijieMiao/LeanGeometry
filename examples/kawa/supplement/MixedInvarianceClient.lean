module

public import MixedInvarianceOverlap
import Mathlib.Util.AssertNoSorry

/-!
# Expected types and independent applications of mixed-norm invariance
-/

public section
namespace KAWA.MixedInvarianceClient

open Function RealChart Set Complex
open scoped Manifold ContDiff

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
  {T S : E [×m]→L[ℝ] ℝ} {L J K : E →L[ℝ] E} {b c : E →L[ℝ] E →L[ℝ] ℝ}

example (hJ : ∀ u, L (J u) = K (L u)) (h : ∀ v, T v = S (L ∘ v))
    (σ : Fin m → Bool) (v : Fin m → E) :
    mixedComponent J σ T v = mixedComponent K σ S (L ∘ v) :=
  mixedComponent_change hJ h σ v

variable [FiniteDimensional ℝ E]
local notation "Idx" => Fin (Module.finrank ℝ E)

example (hb : ∀ v ≠ 0, 0 < b v v) (e f : Module.Basis Idx ℝ E)
    (he : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, b (f i) (f j) = if i = j then 1 else 0)
    (σ : Fin m → Bool) :
    Real.sqrt (∑ a : Fin m → Idx, ‖mixedComponent J σ T (e ∘ a)‖ ^ 2) =
    Real.sqrt (∑ a : Fin m → Idx, ‖mixedComponent J σ T (f ∘ a)‖ ^ 2) :=
  mixedFrameNorm_eq hb e f he hf J σ T

example (hb : ∀ v ≠ 0, 0 < b v v) (e : Module.Basis Idx ℝ E)
    (he : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (σ : Fin m → Bool) :
    mixedNorm b J σ T =
      Real.sqrt (∑ a : Fin m → Idx, ‖mixedComponent J σ T (e ∘ a)‖ ^ 2) :=
  mixedNorm_eq hb e he J σ T

example (hs : Surjective L) (hsymm : ∀ u v, b u v = b v u)
    (hb : ∀ v ≠ 0, 0 < b v v) (hc : ∀ v ≠ 0, 0 < c v v)
    (he : ∀ u v, b u v = c (L u) (L v))
    (hJ : ∀ u, L (J u) = K (L u)) (h : ∀ v, T v = S (L ∘ v))
    (σ : Fin m → Bool) :
    mixedNorm b J σ T = mixedNorm c K σ S :=
  mixedNorm_change hs hsymm hb hc he hJ h σ

end Real

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

noncomputable example : V →L[ℝ] V := chartJ n
example (v : V) : chartJ n v = I • v := chartJ_apply v
example (v : V) : chartJ n (chartJ n v) = -v := chartJ_sq v

example (g : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    chartMetric g e z (I • u) (I • v) = chartMetric g e z u v :=
  chartMetric_chartJ g e hz u v

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (e f : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hy : e.val.symm z ∈ f.val.source) (v : V) :
    fderiv ℝ (f.val ∘ e.val.symm) z (I • v) = I • fderiv ℝ (f.val ∘ e.val.symm) z v :=
  chartJ_change e f hz hy v

example (b : ↥(closedForms n X)) (e f : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (hp : ∀ d : Chart n X, x ∈ d.val.source →
      ∀ v : V, v ≠ 0 → 0 < b.val d (d.val x) ![v,I • v])
    {T S : V [×m]→L[ℝ] ℝ}
    (hT : ∀ w, T w = S (fderiv ℝ (f.val ∘ e.val.symm) (e.val x) ∘ w))
    (σ : Fin m → Bool) :
    mixedNorm (chartMetric b e (e.val x)) (chartJ n) σ T =
      mixedNorm (chartMetric b f (f.val x)) (chartJ n) σ S :=
  chart_mixedNorm_change b e f he hf hp hT σ

variable {U : Set X}

example (b : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ d : Chart n X, ∀ z ∈ d.val.target, d.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < b.val d z ![v,I • v])
    (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (k : ℕ) (σ : Fin (2+k) → Bool) :
    mixedNorm (chartMetric b e (e.val x)) (chartJ n) σ
      (covariantJet (christoffel (chartMetric b e)) (chartForm w e) k (e.val x)) =
    mixedNorm (chartMetric b f (f.val x)) (chartJ n) σ
      (covariantJet (christoffel (chartMetric b f)) (chartForm w f) k (f.val x)) :=
  chartForm_mixedNorm_change b ho hp w e f hx he hf k σ

example (b : ↥(closedForms n X)) (ho : IsOpen U)
    (hp : ∀ d : Chart n X, ∀ z ∈ d.val.target, d.val.symm z ∈ U →
      ∀ v : V, v ≠ 0 → 0 < b.val d z ![v,I • v])
    (w : ↥(closedForms n X)) (e f : Chart n X)
    {x : X} (hx : x ∈ U) (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (k : ℕ) (σ : Fin (2+k) → Bool) :
    mixedNorm (chartMetric b e (e.val x)) (chartJ n) σ
      (covariantJet (christoffel (chartMetric b e)) (bilinearTensor V ∘ chartMetric w e)
        k (e.val x)) =
    mixedNorm (chartMetric b f (f.val x)) (chartJ n) σ
      (covariantJet (christoffel (chartMetric b f)) (bilinearTensor V ∘ chartMetric w f)
        k (f.val x)) :=
  chartMetric_mixedNorm_change b ho hp w e f hx he hf k σ

end KAWA.MixedInvarianceClient

assert_no_sorry KAWA.RealChart.mixedComponent_change
#print axioms KAWA.RealChart.mixedComponent_change
assert_no_sorry KAWA.RealChart.mixedFrameNorm_eq
#print axioms KAWA.RealChart.mixedFrameNorm_eq
assert_no_sorry KAWA.RealChart.mixedNorm_eq
#print axioms KAWA.RealChart.mixedNorm_eq
assert_no_sorry KAWA.RealChart.mixedNorm_change
#print axioms KAWA.RealChart.mixedNorm_change
assert_no_sorry KAWA.RealChart.chartJ
#print axioms KAWA.RealChart.chartJ
assert_no_sorry KAWA.RealChart.chartJ_apply
#print axioms KAWA.RealChart.chartJ_apply
assert_no_sorry KAWA.RealChart.chartJ_sq
#print axioms KAWA.RealChart.chartJ_sq
assert_no_sorry KAWA.RealChart.chartMetric_chartJ
#print axioms KAWA.RealChart.chartMetric_chartJ
assert_no_sorry KAWA.RealChart.chartJ_change
#print axioms KAWA.RealChart.chartJ_change
assert_no_sorry KAWA.RealChart.chart_mixedNorm_change
#print axioms KAWA.RealChart.chart_mixedNorm_change
assert_no_sorry KAWA.RealChart.chartForm_mixedNorm_change
#print axioms KAWA.RealChart.chartForm_mixedNorm_change
assert_no_sorry KAWA.RealChart.chartMetric_mixedNorm_change
#print axioms KAWA.RealChart.chartMetric_mixedNorm_change
