module

public import KawaQin.VolumeRigidity
public import LeanWorkspace.KAWA.FlowClass
import Mathlib.Tactic.Linarith

/-! # KAWA §§4 and 6.2. The actual real volume of a solution -/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {τ : ℝ≥0∞} {t : ℝ}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

namespace IsKahlerRicciFlowOn

theorem kahler_at_time (hw : IsKahlerRicciFlowOn w₀ w τ)
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) : IsKahler (w t) := by
  obtain ⟨S, _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht'
  have h := ENNReal.toReal_lt_of_lt_ofReal h1
  rw [ENNReal.toReal_ofReal ht] at h
  obtain ⟨_, _, hp, _⟩ := hw S (ht.trans_lt h) h2.le
  exact hp t ⟨ht,h⟩

/-- The slope may be any representative of 2π c₁(K_X). -/
theorem class_eq_ray (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀)
    (ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀))
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    classOf n X (w t) = classOf n X (w₀ + t • a) := by
  rw [hw.class_eq h₀ ht ht', map_add, map_smul, ha, smul_neg, smul_smul, mul_comm t,
    sub_eq_add_neg]

theorem volume_formula (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀)
    (ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀))
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    (n.factorial : ℝ) * kahlerMetricVolume (hw.kahler_at_time ht ht') =
      topPowerIntegral h₀ (w₀ + t • a) := by
  rw [← topPowerIntegral_eq_of_class_eq h₀ (hw.class_eq_ray h₀ ha ht ht'),
    topPowerIntegral_eq_volume h₀ (hw.kahler_at_time ht ht')]
  rfl

/-- The volume agrees with a single degree-at-most-n polynomial throughout the
interval. Its coefficients are independent of any choice of solution. -/
theorem volume_polynomial (hw : IsKahlerRicciFlowOn w₀ w τ) (h₀ : IsKahler w₀) :
    ∃ p : Polynomial ℝ, p.degree < ↑(n + 1) ∧ ∀ (t : ℝ) (ht : 0 ≤ t)
      (ht' : ENNReal.ofReal t < τ), p.eval t = kahlerMetricVolume (hw.kahler_at_time ht ht') := by
  let a := -ricciVolume (kahlerVolume w₀ h₀)
  have ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀) := by
    unfold a
    rw [← neg_one_smul ℝ (ricciVolume _), map_smul, neg_one_smul, ricciVolume_class h₀]
  obtain ⟨p,hd,he⟩ := topPowerIntegral_polynomial h₀ w₀ a
  have hf := (factorial_pos_real n).ne'
  refine ⟨Polynomial.C (n.factorial : ℝ)⁻¹ * p, ?_, fun s hs hs' ↦ ?_⟩
  · rwa [Polynomial.degree_C_mul (inv_ne_zero hf)]
  rw [Polynomial.eval_C_mul, he, ← hw.volume_formula h₀ ha hs hs', inv_mul_cancel_left₀ hf]

theorem volume_constant_of_firstChern_zero (hw : IsKahlerRicciFlowOn w₀ w τ)
    (h₀ : IsKahler w₀) (hc : firstChernClass w₀ h₀ = 0)
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t < τ) :
    kahlerMetricVolume (hw.kahler_at_time ht ht') = kahlerMetricVolume h₀ := by
  have hh := hw.class_eq h₀ ht ht'
  rw [hc, smul_zero, sub_zero] at hh
  have e := topPowerIntegral_eq_of_class_eq h₀ hh
  rw [topPowerIntegral_eq_volume h₀ (hw.kahler_at_time ht ht'), topPowerIntegral_eq_volume h₀ h₀] at e
  exact mul_left_cancel₀ (factorial_pos_real n).ne' e

/-- No particular positive representative of a is required. -/
theorem ray_control_of_volume_bound (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) (ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀))
    {C : ℝ} (hC : ∀ (s : ℝ) (hs : 0 ≤ s), kahlerMetricVolume
      (hw.kahler_at_time hs ENNReal.ofReal_lt_top) ≤ C) :
    (∀ s : ℝ, 0 ≤ s → classOf n X (w₀ + s • a) ∈ kahlerCone n X) ∧
    (∀ s : ℝ, 0 ≤ s → topPowerIntegral h₀ (w₀ + s • a) ≤ (n.factorial : ℝ) * C) := by
  constructor
  · intro s hs
    rw [← hw.class_eq_ray h₀ ha hs ENNReal.ofReal_lt_top]
    exact ⟨_, hw.kahler_at_time hs ENNReal.ofReal_lt_top, rfl⟩
  · intro s hs
    rw [← hw.volume_formula h₀ ha hs ENNReal.ofReal_lt_top]
    exact mul_le_mul_of_nonneg_left (hC s hs) (factorial_pos_real n).le

/-- Vanishing of the integrated trace of every representative of the slope. -/
theorem integral_slope_zero_of_bounded_volume (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) (ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀))
    {C : ℝ} (hC : ∀ (s : ℝ) (hs : 0 ≤ s), kahlerMetricVolume
      (hw.kahler_at_time hs ENNReal.ofReal_lt_top) ≤ C) :
    (∫ x, metricTrace h₀ a x ∂(riemannianVolumeMeasure (realEuclideanModel n) X
      (realMetric h₀))) = 0 := by
  obtain ⟨hk, h⟩ := hw.ray_control_of_volume_bound h₀ ha hC
  exact integral_first_variation_zero h₀ hk h

end IsKahlerRicciFlowOn
end KAWA
