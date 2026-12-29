module

public import LeanGeometry.Geometry.Kahler.TopPower

/-!
# A uniform trace estimate for small positive shifts

For the mass estimate towards Tosatti, KAWA v5, Theorem 4.9 (p. 31), choose
the shift from the polynomial of top powers before taking a Kähler
representative. Translating the line through that representative preserves
the polynomial and hence its first variation.
-/

public section
noncomputable section
namespace KAWA.Mass

set_option maxSynthPendingDepth 3

open MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- A single positive shift works for every Kähler representative of the shifted class. -/
theorem exists_small_shift (hp : IsKahler p) (h : 0 < topPowerIntegral hp α) :
    ∃ t : ℝ, 0 < t ∧ ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
      classOf n X q = classOf n X (α + t • p) →
      (2 * t) * (∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp)) <
        ∫ x, relativeDet hp q x ∂μ(hp) := by
  obtain ⟨P, _, he⟩ := topPowerIntegral_polynomial hp α p
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (2 * t) * P.derivative.eval t < P.eval t := by
    have hc : Continuous (fun t : ℝ ↦ (2 * t) * P.derivative.eval t) :=
      (continuous_const.mul continuous_id).mul P.derivative.continuous
    apply hc.continuousAt.eventually_lt P.continuous.continuousAt
    simpa only [mul_zero, zero_mul, he, zero_smul, add_zero] using h
  obtain ⟨t, ht, hlt⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ?_⟩
  intro q hq hclass
  obtain ⟨R, _, hr, hd⟩ := topPowerIntegral_variation hp (q - t • p) p
  have hpoly : P = R := by
    apply Polynomial.funext
    intro s
    rw [he, hr]
    apply topPowerIntegral_eq_of_class_eq hp
    rw [map_add, map_add, map_sub, hclass, map_add, add_sub_cancel_right]
  have htq : q - t • p + t • p = q := sub_add_cancel _ _
  have hderiv : R.derivative.eval t =
      (n.factorial : ℝ) * ∫ x, relativeDet hp q x * metricTrace hq p x ∂μ(hp) := by
    have hdq : R.derivative.eval t =
        (n.factorial : ℝ) * ∫ x, metricTrace hq p x ∂μ(hq) := by
      simpa only [htq] using hd t (htq.symm ▸ hq)
    rw [hdq, integral_realMetric_eq_integral_det_ratio hp hq]
    rfl
  rw [hpoly, hderiv, hr, htq, topPowerIntegral, mul_left_comm] at hlt
  exact (mul_lt_mul_iff_right₀ (factorial_pos_real n)).mp hlt

end KAWA.Mass
