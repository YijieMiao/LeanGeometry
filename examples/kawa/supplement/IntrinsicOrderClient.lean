module

public import IntrinsicOrderKahler
import Mathlib.Util.AssertNoSorry

/-!
# Independent clients for real covariant derivatives and estimates
-/

public section
noncomputable section
namespace KAWA.IntrinsicOrderClient
open Set Function RealChart Matrix
open scoped ContDiff Matrix.Norms.Elementwise

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} {m : ℕ}
local notation "T(" k ")" => (E [×k]→L[ℝ] ℝ)
local notation "G" => (E →L[ℝ] E →L[ℝ] E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

example : G →L[ℝ] T(m) →L[ℝ] E →L[ℝ] T(m) := connectionAction E m

example (A : G) (F : T(m)) (v : E) (w : Fin m → E) :
    connectionAction E m A F v w = ∑ i, F (update w i (A v (w i))) :=
  connectionAction_apply A F v w

example (Γ : E → G) (F : E → T(m)) : E → T(m+1) := covariantDeriv Γ F

example (Γ : E → G) (F : E → T(m)) (z v : E) (w : Fin m → E) :
    covariantDeriv Γ F z (Fin.cons v w) =
      fderiv ℝ F z v w - ∑ i, F z (update w i (Γ z v (w i))) :=
  covariantDeriv_apply Γ F z v w

example (Γ : E → G) (F : E → T(m)) : (j : ℕ) → E → T(m+j) := covariantJet Γ F

example (Γ : E → G) (F : E → T(m)) : covariantJet Γ F 0 = F := covariantJet_zero Γ F

example (Γ : E → G) (F : E → T(m)) (j : ℕ) (z v : E) (w : Fin (m+j) → E) :
    covariantJet Γ F (j+1) z (Fin.cons v w) =
      fderiv ℝ (covariantJet Γ F j) z v w -
        ∑ i, covariantJet Γ F j z (update w i (Γ z v (w i))) :=
  covariantJet_succ_apply Γ F j z v w

example (Γ : E → G) (F : E → T(m)) (ho : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hF : ContDiffOn ℝ ∞ F U) (k : ℕ) : ContDiffOn ℝ ∞ (covariantJet Γ F k) U :=
  contDiffOn_covariantJet ho hΓ hF k

example (Γ : E → G) (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : E → T(m), ContDiffOn ℝ ∞ F U → ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k+j, ‖iteratedFDeriv ℝ i F z‖ ≤ B) →
      ‖iteratedFDeriv ℝ j (covariantJet Γ F k) z‖ ≤ C * B :=
  exists_covariantJet_derivative_bound ho hk hs hΓ m k j

example (Γ : E → G) (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : E → T(m), ContDiffOn ℝ ∞ F U → ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i F z‖ ≤ B) → ∀ j ≤ k, ‖covariantJet Γ F j z‖ ≤ C * B :=
  exists_covariantJet_bound ho hk hs hΓ m k

example : (E → Bilin) → E → G := christoffel
example : Bilin →ₗᵢ[ℝ] T(2) := bilinearTensor E
example (b : Bilin) (w : Fin 2 → E) : bilinearTensor E b w = b (w 0) (w 1) :=
  bilinearTensor_apply b w

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] ℝ}
local notation "Ix" => Fin (Module.finrank ℝ E)
local notation "Fr" => Module.Basis Ix ℝ E

example (hp : ∀ v ≠ 0, 0 < b v v) : b.IsInvertible := positive_invertible hp
example {z : E} (hp : ∀ v ≠ 0, 0 < g z v v) (u v w : E) :
    g z (christoffel g z u v) w =
      (fderiv ℝ g z u v w + fderiv ℝ g z v u w - fderiv ℝ g z w u v) / 2 :=
  christoffel_pairing hp u v w

example (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hp : ∀ z ∈ U, ∀ v ≠ 0, 0 < g z v v) :
    ContDiffOn ℝ ∞ (christoffel g) U := contDiffOn_christoffel ho hg hp

example (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (h : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hp : ∀ z ∈ U, ∀ v ≠ 0, 0 < g z v v) {z : E} (hz : z ∈ U) (v w : E) :
    christoffel g z v w = christoffel g z w v := christoffel_symm ho hg h hp hz v w

example (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (h : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hp : ∀ z ∈ U, ∀ v ≠ 0, 0 < g z v v) {z : E} (hz : z ∈ U) (u v w : E) :
    fderiv ℝ g z u v w = g z (christoffel g z u v) w + g z v (christoffel g z u w) :=
  christoffel_metric ho hg h hp hz u v w

example (h : ∀ v w, b v w = b w v) (hp : ∀ v ≠ 0, 0 < b v v) :
    ∃ e : Fr, ∀ i j : Ix, b (e i) (e j) = if i = j then 1 else 0 := exists_metric_frame h hp

example : Fr → T(m) → ℝ := frameNorm
example : Bilin → T(m) → ℝ := metricNorm

example (hp : ∀ v ≠ 0, 0 < b v v) (e f : Fr)
    (he : ∀ i j : Ix, b (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j : Ix, b (f i) (f j) = if i = j then 1 else 0) (F : T(m)) :
    frameNorm e F = frameNorm f F := frameNorm_eq hp e f he hf F

example (hp : ∀ v ≠ 0, 0 < b v v) (e : Fr)
    (he : ∀ i j : Ix, b (e i) (e j) = if i = j then 1 else 0) (F : T(m)) :
    metricNorm b F = frameNorm e F := metricNorm_eq hp e he F

example (hk : IsCompact K) (hg : ContinuousOn g K) (hp : ∀ z ∈ K, ∀ v ≠ 0, 0 < g z v v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ K, ∀ v, g z v v = 1 → ‖v‖ ≤ L :=
  exists_metric_unit_bound hk hg hp

example (e : Fr) (F : T(m)) {L : ℝ} (hl : 0 ≤ L) (he : ∀ i, ‖e i‖ ≤ L) :
    frameNorm e F ≤ Real.sqrt (Fintype.card (Fin m → Ix) : ℝ) * L^m * ‖F‖ :=
  frameNorm_le e F hl he

example (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ z ∈ U, ∀ v w, g z v w = g z w v) (hp : ∀ z ∈ U, ∀ v ≠ 0, 0 < g z v v)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : E → T(m), ContDiffOn ℝ ∞ F U → ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i F z‖ ≤ B) → (∑ j ∈ Finset.range (k+1),
        metricNorm (g z) (covariantJet (christoffel g) F j z)) ≤ C * B :=
  exists_metricNorm_covariantJet_bound ho hk hs hg h hp m k

example (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ z ∈ U, ∀ v w, g z v w = g z w v) (hp : ∀ z ∈ U, ∀ v ≠ 0, 0 < g z v v)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : E → Bilin, ContDiffOn ℝ ∞ F U → ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i F z‖ ≤ B) → (∑ j ∈ Finset.range (k+1),
        metricNorm (g z) (covariantJet (christoffel g) (bilinearTensor E ∘ F) j z)) ≤ C * B :=
  exists_real_bilinear_covariantJet_bound ho hk hs hg h hp k

end Real

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Pair" => (V →L[ℝ] V →L[ℝ] ℝ)

example (L : ℂ →L[ℝ] ℝ) : M →L[ℝ] Pair := matrixPair L
example (L : ℂ →L[ℝ] ℝ) (A : M) (u v : V) :
    matrixPair L A u v = 2 * L (star u ⬝ᵥ (A *ᵥ v)) := matrixPair_apply L A u v

example (w : ↥(closedForms n X)) (e : Chart n X) : V → Pair := chartMetric w e
example (w : ↥(closedForms n X)) (e : Chart n X) : V → V [×2]→L[ℝ] ℝ := chartForm w e

example (w : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (u v : V) : chartMetric w e z u v = w.val e z ![u,Complex.I • v] :=
  chartMetric_apply w e hz u v

example (w : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : Fin 2 → V) : chartForm w e z v = w.val e z v := chartForm_apply w e hz v

example (g : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (u v : V) : chartMetric g e z u v = chartMetric g e z v u := chartMetric_symm g e hz u v

example (g : ↥(closedForms n X)) (e : Chart n X) :
    ContDiffOn ℝ ∞ (chartMetric g e) e.val.target := contDiffOn_chartMetric g e

example {W K : Set V} (ho : IsOpen W) (hk : IsCompact K) (hs : K ⊆ W)
    (g : ↥(closedForms n X)) (e : Chart n X) (he : W ⊆ e.val.target)
    (hp : ∀ z ∈ W, ∀ v : V, v ≠ 0 → 0 < g.val e z ![v,Complex.I • v]) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ↥(closedForms n X), ∀ z ∈ K, ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (metricMatrix w e) z‖ ≤ B) →
      (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric g e z)
        (covariantJet (christoffel (chartMetric g e)) (chartForm w e) j z)) +
      (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric g e z)
        (covariantJet (christoffel (chartMetric g e))
          (bilinearTensor V ∘ chartMetric w e) j z)) ≤ C * B :=
  exists_kahler_chart_bound ho hk hs g e he hp k

end KAWA.IntrinsicOrderClient

assert_no_sorry KAWA.RealChart.connectionAction
#print axioms KAWA.RealChart.connectionAction
assert_no_sorry KAWA.RealChart.connectionAction_apply
#print axioms KAWA.RealChart.connectionAction_apply
assert_no_sorry KAWA.RealChart.covariantDeriv
#print axioms KAWA.RealChart.covariantDeriv
assert_no_sorry KAWA.RealChart.covariantDeriv_apply
#print axioms KAWA.RealChart.covariantDeriv_apply
assert_no_sorry KAWA.RealChart.covariantJet
#print axioms KAWA.RealChart.covariantJet
assert_no_sorry KAWA.RealChart.covariantJet_zero
#print axioms KAWA.RealChart.covariantJet_zero
assert_no_sorry KAWA.RealChart.covariantJet_succ_apply
#print axioms KAWA.RealChart.covariantJet_succ_apply
assert_no_sorry KAWA.RealChart.contDiffOn_covariantJet
#print axioms KAWA.RealChart.contDiffOn_covariantJet
assert_no_sorry KAWA.RealChart.exists_covariantJet_derivative_bound
#print axioms KAWA.RealChart.exists_covariantJet_derivative_bound
assert_no_sorry KAWA.RealChart.exists_covariantJet_bound
#print axioms KAWA.RealChart.exists_covariantJet_bound
assert_no_sorry KAWA.RealChart.positive_invertible
#print axioms KAWA.RealChart.positive_invertible
assert_no_sorry KAWA.RealChart.christoffel
#print axioms KAWA.RealChart.christoffel
assert_no_sorry KAWA.RealChart.christoffel_pairing
#print axioms KAWA.RealChart.christoffel_pairing
assert_no_sorry KAWA.RealChart.contDiffOn_christoffel
#print axioms KAWA.RealChart.contDiffOn_christoffel
assert_no_sorry KAWA.RealChart.christoffel_symm
#print axioms KAWA.RealChart.christoffel_symm
assert_no_sorry KAWA.RealChart.christoffel_metric
#print axioms KAWA.RealChart.christoffel_metric
assert_no_sorry KAWA.RealChart.exists_metric_frame
#print axioms KAWA.RealChart.exists_metric_frame
assert_no_sorry KAWA.RealChart.frameNorm
#print axioms KAWA.RealChart.frameNorm
assert_no_sorry KAWA.RealChart.frameNorm_eq
#print axioms KAWA.RealChart.frameNorm_eq
assert_no_sorry KAWA.RealChart.metricNorm
#print axioms KAWA.RealChart.metricNorm
assert_no_sorry KAWA.RealChart.metricNorm_eq
#print axioms KAWA.RealChart.metricNorm_eq
assert_no_sorry KAWA.RealChart.exists_metric_unit_bound
#print axioms KAWA.RealChart.exists_metric_unit_bound
assert_no_sorry KAWA.RealChart.frameNorm_le
#print axioms KAWA.RealChart.frameNorm_le
assert_no_sorry KAWA.RealChart.bilinearTensor
#print axioms KAWA.RealChart.bilinearTensor
assert_no_sorry KAWA.RealChart.bilinearTensor_apply
#print axioms KAWA.RealChart.bilinearTensor_apply
assert_no_sorry KAWA.RealChart.exists_metricNorm_covariantJet_bound
#print axioms KAWA.RealChart.exists_metricNorm_covariantJet_bound
assert_no_sorry KAWA.RealChart.exists_real_bilinear_covariantJet_bound
#print axioms KAWA.RealChart.exists_real_bilinear_covariantJet_bound
assert_no_sorry KAWA.RealChart.matrixPair
#print axioms KAWA.RealChart.matrixPair
assert_no_sorry KAWA.RealChart.matrixPair_apply
#print axioms KAWA.RealChart.matrixPair_apply
assert_no_sorry KAWA.RealChart.chartMetric
#print axioms KAWA.RealChart.chartMetric
assert_no_sorry KAWA.RealChart.chartForm
#print axioms KAWA.RealChart.chartForm
assert_no_sorry KAWA.RealChart.chartMetric_apply
#print axioms KAWA.RealChart.chartMetric_apply
assert_no_sorry KAWA.RealChart.chartForm_apply
#print axioms KAWA.RealChart.chartForm_apply
assert_no_sorry KAWA.RealChart.chartMetric_symm
#print axioms KAWA.RealChart.chartMetric_symm
assert_no_sorry KAWA.RealChart.contDiffOn_chartMetric
#print axioms KAWA.RealChart.contDiffOn_chartMetric
assert_no_sorry KAWA.RealChart.exists_kahler_chart_bound
#print axioms KAWA.RealChart.exists_kahler_chart_bound
