module

public import ClassLifespan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The expanding class, linear volume growth and rescaled limit, Example 3.14 -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

local notation "V" => (Fin 1 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms 1 X)} {w : ℝ → ↥(closedForms 1 X)}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8


theorem normalized_class_limit (ha : IsKahler a) (hw : IsKahlerRicciFlowOn a w ⊤) :
    letI := moduleTopology ℝ (H11 1 X)
    Tendsto (fun t ↦ classOf 1 X (t⁻¹ • w t)) atTop
      (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha)) := by
  let := moduleTopology ℝ (H11 1 X)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (H11 1 X)
  let := ModuleTopology.continuousSMul ℝ (H11 1 X)
  have h : Tendsto (fun t : ℝ ↦ t⁻¹ • classOf 1 X a -
      (2 * Real.pi) • firstChernClass a ha) atTop
      (𝓝 ((0 : ℝ) • classOf 1 X a - (2 * Real.pi) • firstChernClass a ha)) :=
    (tendsto_inv_atTop_zero.smul tendsto_const_nhds).sub tendsto_const_nhds
  rw [zero_smul,zero_sub,← neg_smul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [map_smul,hw.class_eq ha ht.le ENNReal.ofReal_lt_top,smul_sub,smul_smul,
    mul_comm (2 * Real.pi) t,inv_mul_cancel_left₀ ht.ne']

theorem negative_curve_expansion [ConnectedSpace X] (hb : IsKahler b)
    (he : ricciForm b hb = (-2 : ℝ) • b) (ha : IsKahler a) :
    letI := moduleTopology ℝ (H11 1 X)
    (2 * Real.pi) • firstChernClass a ha = (-2 : ℝ) • classOf 1 X b ∧
    ∃ r : ℝ, 0 < r ∧ classOf 1 X a = r • classOf 1 X b ∧
      (∀ t : ℝ, 0 ≤ t → classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 1 X) ∧
      flowTime a = ⊤ ∧
      ∃ w, IsForwardMaximal a w ⊤ ∧
        (∀ t : ℝ, 0 ≤ t → classOf 1 X (w t) = (r + 2*t) • classOf 1 X b ∧
          flowVol ha w t = (r + 2*t) * kahlerMetricVolume hb) ∧
        0 < 2 * kahlerMetricVolume hb ∧
        Tendsto (fun t ↦ flowVol ha w t / t) atTop (𝓝 (2 * kahlerMetricVolume hb)) ∧
        Tendsto (fun t ↦ classOf 1 X (t⁻¹ • w t)) atTop
          (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha)) := by
  let := moduleTopology ℝ (H11 1 X)
  have hc : (2 * Real.pi) • firstChernClass a ha = (-2 : ℝ) • classOf 1 X b := by
    rw [← ricciVolume_class ha (kahlerVolume b hb),← ricciForm,he,map_smul]
  obtain ⟨r,hr,h⟩ := curve_kahler_class hb ha
  have heq (t : ℝ) : classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha = (r + 2*t) • classOf 1 X b := by
    rw [class_ray_einstein hb ha he h,neg_mul,sub_neg_eq_add]
  have hk (t : ℝ) (ht : 0 ≤ t) : classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 1 X := by
    rw [heq,curve_cone hb]
    positivity
  have ht : flowTime a = ⊤ := flowTime_of_class_test ha fun t ht ↦
    iff_of_true (hk t ht) ENNReal.ofReal_lt_top
  obtain ⟨w,hw⟩ := forward_solution_at ha ht
  have hm (t : ℝ) (ht : 0 ≤ t) :
      classOf 1 X (w t) = (r + 2*t) • classOf 1 X b ∧
      flowVol ha w t = (r + 2*t) * kahlerMetricVolume hb := by
    have h₁ := (hw.2.1.class_eq ha ht ENNReal.ofReal_lt_top).trans (heq t)
    have h₂ := hw.2.1.kahler_at_time ht ENNReal.ofReal_lt_top
    exact ⟨h₁,(flowVol_eq ha h₂).trans (curve_volume_of_class hb h₂ h₁)⟩
  refine ⟨hc,r,hr,h,hk,ht,w,hw,hm,mul_pos (by norm_num) (kahlerMetricVolume_pos hb),
    ?_,normalized_class_limit ha hw.2.1⟩
  have hl : Tendsto (fun t : ℝ ↦ (r * t⁻¹ + 2) * kahlerMetricVolume hb)
      atTop (𝓝 ((r * 0 + 2) * kahlerMetricVolume hb)) :=
    ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds).mul tendsto_const_nhds
  rw [mul_zero,zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(hm t ht.le).2]
  field_simp

end KAWA
