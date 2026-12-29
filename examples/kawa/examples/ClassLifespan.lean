module

public import CurveClass

/-! # Reading off the maximal flow from the Kähler cone in KAWA §3.5 -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal


variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8


/-- A finite or infinite endpoint detected by all real times. -/
theorem flowTime_of_class_test (hb : IsKahler b) {τ : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 ≤ t →
      (classOf n X b - (2 * Real.pi * t) • firstChernClass b hb ∈ kahlerCone n X ↔
        ENNReal.ofReal t < τ)) : flowTime b = τ := by
  have he (t : ℝ) (ht : 0 ≤ t) : ENNReal.ofReal t < flowTime b ↔ ENNReal.ofReal t < τ := by
    rw [flowTime_eq_classTime hb,← (classTime_spec n X b hb _).2.1 t ht]
    exact h t ht
  apply le_antisymm
  · by_contra! ht
    obtain ⟨t,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
    exact (he t (ENNReal.ofReal_pos.mp (bot_le.trans_lt h₁)).le).mp h₂ |>.not_ge h₁.le
  · by_contra! ht
    obtain ⟨t,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
    exact (he t (ENNReal.ofReal_pos.mp (bot_le.trans_lt h₁)).le).mpr h₂ |>.not_ge h₁.le

theorem class_ray_einstein (hb : IsKahler b) (ha : IsKahler a)
    {r c : ℝ} (he : ricciForm b hb = r • b)
    (h : classOf n X a = c • classOf n X b) (t : ℝ) :
    classOf n X a - (2 * Real.pi * t) • firstChernClass a ha =
      (c - r * t) • classOf n X b := by
  have hr : (2 * Real.pi) • firstChernClass a ha = r • classOf n X b := by
    rw [← ricciVolume_class ha (kahlerVolume b hb),← ricciForm,he,map_smul]
  rw [h,mul_comm (2 * Real.pi) t,← smul_smul,hr,smul_smul,mul_comm t r,sub_smul]

theorem forward_solution_at (hb : IsKahler b) {τ : ℝ≥0∞} (he : flowTime b = τ) :
    ∃ w, IsForwardMaximal b w τ :=
  exists_forwardMaximal_iff.mpr ⟨he ▸ positive_flow_time hb,he.symm⟩

/-- Evaluate the time-dependent volume as a total real function for taking limits. -/
@[expose] def flowVol (hb : IsKahler b) (w : ℝ → ↥(closedForms n X)) (t : ℝ) : ℝ :=
  topPowerIntegral hb (w t) / (n.factorial : ℝ)

theorem flowVol_eq (hb : IsKahler b) {t : ℝ} (ht : IsKahler (w t)) :
    flowVol hb w t = kahlerMetricVolume ht := by
  rw [flowVol,topPowerIntegral_eq_volume hb ht]
  change (n.factorial : ℝ) * kahlerMetricVolume ht / n.factorial = _
  exact mul_div_cancel_left₀ _ (factorial_pos_real n).ne'

end KAWA
