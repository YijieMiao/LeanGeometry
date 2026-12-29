module

public import MStrict

/-!
# The exact coefficient for a Kähler background

Tosatti, *The Calabi–Yau Theorem and Kähler Currents*, arXiv:1505.02124v3,
Theorem 2.3, pp. 7–8. We obtain the ratio of the top integral to its
first variation at zero in the algebraic pairing of `MStrict`. Smooth
prescribed-volume solvability remains an explicit hypothesis.
-/

public section
noncomputable section
namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)} {P : Polynomial ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

private theorem shifted_derivative (hp : IsKahler p)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p))
    {t : ℝ} (hq : IsKahler q) (hclass : classOf n X q = classOf n X (α + t • p)) :
    P.derivative.eval t =
      (n.factorial : ℝ) * ∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp) := by
  obtain ⟨R, _, hr, hd⟩ := topPowerIntegral_variation hp (q - t • p) p
  have hpoly : P = R := by
    apply Polynomial.funext
    intro s
    rw [hP, hr]
    apply topPowerIntegral_eq_of_class_eq hp
    rw [map_add, map_add, map_sub, hclass, map_add, add_sub_cancel_right]
  have htq : q - t • p + t • p = q := sub_add_cancel _ _
  have hdq : R.derivative.eval t =
      (n.factorial : ℝ) * ∫ x, metricTrace hq p x ∂μ(hq) := by
    simpa only [htq] using hd t (htq.symm ▸ hq)
  rw [hpoly, hdq, integral_realMetric_eq_integral_det_ratio hp hq]
  rfl

private theorem integral_strictly_positive [Nonempty X] (hp : IsKahler p) {f : X → ℝ}
    (hc : Continuous f) (hf : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ(hp) := by
  have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp) hc
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hf x).le) hi,
    show Function.support f = univ from eq_univ_of_forall fun x ↦ (hf x).ne']
  let : (μ(hp)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

/-- At a positive shift the volume solver supplies a representative depending on
the test, but both polynomial factors depend only on the class. -/
theorem ratio_product [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α))
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p))
    {L : Test n X} (hl : L ∈ tests n X) (hz : transpose hp L = 0)
    (hpos : ∀ x, 0 < L p x) {t : ℝ} (ht : 0 < t) :
    P.eval t * pair hp L p ≤ (pair hp L α + t * pair hp L p) * P.derivative.eval t := by
  have hm : classOf n X (α + t • p) ∈ kahlerCone n X := by
    rw [map_add]
    exact nef_add_kahler n X _ _ ha ⟨_, hp.smul ht, rfl⟩
  obtain ⟨b, hb, hbc⟩ := hm
  obtain ⟨q, k, hq, hc, hk, he⟩ := hy b hb (L p) hpos
  have hclass := hc.trans hbc
  have hprod := product_inequality hp hq hl hk he
    (integral_strictly_positive hp
      ((continuous_relativeDet hp q).mul (metricTrace hq p).contMDiff.continuous)
      (fun x ↦ mul_pos (det_pos hp hq x) (metricTrace_pos hq hp x)))
  rw [pair_class hp hz hclass, map_add, map_smul, smul_eq_mul] at hprod
  rw [shifted_derivative hp hP hq hclass, hP, ← topPowerIntegral_eq_of_class_eq hp hclass,
    topPowerIntegral, mul_assoc, mul_left_comm (pair hp L α + _)]
  exact mul_le_mul_of_nonneg_left hprod (factorial_pos_real n).le

private theorem ratio_product_zero [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α))
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p))
    {L : Test n X} (hl : L ∈ tests n X) (hz : transpose hp L = 0)
    (hpos : ∀ x, 0 < L p x) :
    topPowerIntegral hp α * pair hp L p ≤ pair hp L α * P.derivative.eval 0 := by
  have hs : Ioi (0 : ℝ) ⊆ {t | P.eval t * pair hp L p ≤
      (pair hp L α + t * pair hp L p) * P.derivative.eval t} :=
    fun _ ht ↦ ratio_product hp ha hy hP hl hz hpos ht
  have h := closure_minimal hs (isClosed_le (P.continuous.mul continuous_const)
    ((continuous_const.add (continuous_id.mul continuous_const)).mul P.derivative.continuous))
  rw [closure_Ioi] at h
  have h0 : P.eval 0 * pair hp L p ≤
      (pair hp L α + 0 * pair hp L p) * P.derivative.eval 0 := h (Set.mem_Ici.mpr le_rfl)
  rwa [hP, zero_smul, add_zero, zero_mul, add_zero] at h0

/-- The trace test forces a strictly positive denominator. The ratio works
for every nonnegative test annihilating exact forms. -/
theorem ratio_dual_estimate [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) :
    0 < P.derivative.eval 0 ∧ 0 < topPowerIntegral hp α / P.derivative.eval 0 ∧
      ∀ L ∈ tests n X, transpose hp L = 0 →
        (topPowerIntegral hp α / P.derivative.eval 0) * pair hp L p ≤ pair hp L α := by
  have ht : 0 < pair hp (metricTrace hp) p :=
    integral_strictly_positive hp (metricTrace hp p).contMDiff.continuous (metricTrace_pos hp hp)
  have hn : 0 ≤ pair hp (metricTrace hp) α := integral_trace_nonneg_of_nef hp ha
  have hd := pos_of_mul_pos_right ((mul_pos hv ht).trans_le
    (ratio_product_zero hp ha hy hP (trace_test hp) (transpose_trace hp)
      (metricTrace_pos hp hp))) hn
  refine ⟨hd, div_pos hv hd, remove_trace_perturbation hp α _ ?_⟩
  intro L hl hz hpos
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  exact ratio_product_zero hp ha hy hP hl hz hpos

/-- One correction gives the exact ratio simultaneously for all positive tests. -/
theorem ratio_pairing [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) :
    0 < P.derivative.eval 0 ∧ 0 < topPowerIntegral hp α / P.derivative.eval 0 ∧
      ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
        (topPowerIntegral hp α / P.derivative.eval 0) * pair hp L p ≤
          pair hp L α + u (transpose hp L) := by
  obtain ⟨hd, ht, h⟩ := ratio_dual_estimate hp ha hv hy hP
  exact ⟨hd, ht, (lamari_pairing_iff hp α _).mpr h⟩

end KAWA.Mass
