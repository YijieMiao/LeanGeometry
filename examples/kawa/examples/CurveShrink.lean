module

public import ClassLifespan
import Mathlib.Tactic.Linarith

/-! # Finite time extinction on curves with Ricci form twice a Kähler form -/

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


theorem positive_curve_extinction [Nonempty X] (hb : IsKahler b) (he : ricciForm b hb = (2 : ℝ) • b)
    (ha : IsKahler a) {r : ℝ} (hr : 0 < r) (h : classOf 1 X a = r • classOf 1 X b) :
    flowTime a = ENNReal.ofReal (r/2) ∧
    (∀ t : ℝ, classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha = (r - 2*t) • classOf 1 X b) ∧
    (∀ t : ℝ, classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 1 X ↔ 0 < r - 2*t) ∧
    classOf 1 X a - (2 * Real.pi * (r/2)) • firstChernClass a ha = 0 ∧
    ∃ w, IsForwardMaximal a w (ENNReal.ofReal (r/2)) ∧
      (∀ t ∈ Ico 0 (r/2), classOf 1 X (w t) = (r - 2*t) • classOf 1 X b ∧
        flowVol ha w t = (r - 2*t) * kahlerMetricVolume hb) ∧
      Tendsto (flowVol ha w) (𝓝[<] (r/2)) (𝓝 0) := by
  have hp : 0 < r/2 := half_pos hr
  have heq := class_ray_einstein hb ha he h
  have hc (t : ℝ) : classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 1 X ↔ 0 < r - 2*t := by
    rw [heq,curve_cone hb]
  have ht : flowTime a = ENNReal.ofReal (r/2) := by
    apply flowTime_of_class_test ha
    intro t _
    rw [hc,ENNReal.ofReal_lt_ofReal_iff hp]
    constructor <;> intro ht <;> linarith
  obtain ⟨w,hw⟩ := forward_solution_at ha ht
  have hm (t : ℝ) (ht : t ∈ Ico 0 (r/2)) :
      classOf 1 X (w t) = (r - 2*t) • classOf 1 X b ∧
        flowVol ha w t = (r - 2*t) * kahlerMetricVolume hb := by
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hp).mpr ht.2
    have h₁ := (hw.2.1.class_eq ha ht.1 hlt).trans (heq t)
    have h₂ := hw.2.1.kahler_at_time ht.1 hlt
    exact ⟨h₁,(flowVol_eq ha h₂).trans (curve_volume_of_class hb h₂ h₁)⟩
  refine ⟨ht,heq,hc,?_,w,hw,hm,?_⟩
  · rw [heq,show r - 2 * (r/2) = 0 by ring,zero_smul]
  have hlim : Tendsto (fun t ↦ (r - 2*t) * kahlerMetricVolume hb)
      (𝓝[<] (r/2)) (𝓝 ((r - 2*(r/2)) * kahlerMetricVolume hb)) :=
    (show Continuous (fun t ↦ (r - 2*t) * kahlerMetricVolume hb) by fun_prop).continuousWithinAt
  rw [show r - 2 * (r/2) = 0 by ring,zero_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with t ht ht'
  exact (hm t ⟨le_of_lt ht',ht⟩).2.symm

end KAWA
