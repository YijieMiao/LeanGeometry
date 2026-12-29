module

public import MOrder
public import MSharp
public import MSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a prescribed smooth volume to uniform positivity

Tosatti, The Calabi-Yau Theorem and Kähler currents, Lemma 2.2.
The density identity is that of a single metric in the prescribed class.
The solution of the smooth volume equation is a separate issue.
-/

public section
noncomputable section
namespace KAWA.Mass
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

theorem det_pos (hp : IsKahler p) (hq : IsKahler q) (x : X) :
    0 < relativeDet hp q x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  rw [relativeDet_chart hp q e hx]
  exact div_pos (metricMatrix_det_pos hq e (e.val.map_source hx))
    (metricMatrix_det_pos hp e (e.val.map_source hx))

/-- Sharp product inequality in Riemannian measure. The metric q may
depend on the test. Only its prescribed volume enters the proof. -/
theorem product_inequality (hp : IsKahler p) (hq : IsKahler q)
    {L : Test n X} (hl : L ∈ tests n X) {k : ℝ} (hk : 0 < k)
    (he : ∀ x, relativeDet hp q x = k * L p x)
    (hb : 0 < ∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp)) :
    (∫ x, relativeDet hp q x ∂μ(hp)) * pair hp L p ≤
    pair hp L q * (∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp)) := by
  let A : X → ℝ := fun x ↦ L q x
  let D := relativeDet hp q
  let B : X → ℝ := fun x ↦ D x * metricTrace hq p x
  have hd : Continuous D := continuous_relativeDet hp q
  have ha : Integrable A μ(hp) :=
    integrable_of_continuous_riemannianVolumeMeasure (realMetric hp) (L q).contMDiff.continuous
  have hi : Integrable B μ(hp) := integrable_of_continuous_riemannianVolumeMeasure
    (realMetric hp) (hd.mul (metricTrace hq p).contMDiff.continuous)
  have hn (x : X) : 0 ≤ B x := mul_nonneg (det_pos hp hq x).le (metricTrace_nonneg hq hp x)
  have hpt (x : X) : D x ^ 2 ≤ k * A x * B x := by
    calc
      D x ^ 2 = k * D x * L p x := by rw [pow_two, mul_right_comm k, ← he]
      _ ≤ k * D x * (metricTrace hq p x * L q x) :=
        mul_le_mul_of_nonneg_left (trace_control hl hp hq x) (mul_nonneg hk.le (det_pos hp hq x).le)
      _ = _ := by unfold A B; ring
  have hiD : Integrable D μ(hp) := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp) hd
  have hsq := sharp_integral hk ha hi hiD (test_nonneg hl hq) hn hpt hb
  have hm : (∫ x, D x ∂μ(hp)) = k * pair hp L p := by
    unfold D
    simp_rw [he,integral_const_mul]
    rfl
  refine le_of_mul_le_mul_left ?_ hk
  change k * ((∫ x, D x ∂μ(hp)) * pair hp L p) ≤
    k * ((∫ x, A x ∂μ(hp)) * (∫ x, B x ∂μ(hp)))
  rw [← mul_assoc, mul_right_comm k, ← hm, ← pow_two, ← mul_assoc]
  exact hsq

/-- The shift is chosen independently of the test, using only top powers
on an affine line. A strictly positive smooth density suffices. -/
theorem positive_density_bound (hp : IsKahler p) {t : ℝ}
    (hshift : ∀ (a : ↥(closedForms n X)) (ha : IsKahler a),
      classOf n X a = classOf n X (α + t • p) →
      (2*t) * (∫ x, relativeDet hp a x * metricTrace ha p x ∂μ(hp)) <
        ∫ x, relativeDet hp a x ∂μ(hp))
    {L : Test n X} (hl : L ∈ tests n X) (hz : transpose hp L = 0)
    (hq : IsKahler q) (hclass : classOf n X q = classOf n X (α + t • p))
    {k : ℝ} (hk : 0 < k) (he : ∀ x, relativeDet hp q x = k * L p x)
    [Nonempty X] [NeZero n] :
    t * pair hp L p ≤ pair hp L α := by
  let B := fun x ↦ relativeDet hp q x * metricTrace hq p x
  have hb : 0 < ∫ x, B x ∂μ(hp) := by
    have hpos (x : X) : 0 < B x := mul_pos (det_pos hp hq x) (metricTrace_pos hq hp x)
    have hi : Integrable B μ(hp) := integrable_of_continuous_riemannianVolumeMeasure
      (realMetric hp) ((continuous_relativeDet hp q).mul (metricTrace hq p).contMDiff.continuous)
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hi]
    rw [show Function.support B = univ from eq_univ_of_forall fun x ↦ (hpos x).ne']
    let : (μ(hp)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
    exact isOpen_univ.measure_pos _ Set.univ_nonempty
  have h1 := product_inequality hp hq hl hk he hb
  have h2 := mul_le_mul_of_nonneg_right (hshift q hq hclass).le
    (show 0 ≤ pair hp L p from integral_nonneg (test_nonneg hl hp))
  have h3 := h2.trans h1
  rw [pair_class hp hz hclass,map_add,map_smul,smul_eq_mul] at h3
  have h4 : 2*t * pair hp L p ≤ pair hp L α + t * pair hp L p := by
    apply le_of_mul_le_mul_right _ hb
    rwa [mul_right_comm (2*t)] at h3
  linarith

end KAWA.Mass
