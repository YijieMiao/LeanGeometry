module

public import ClassLifespan
public import FlatDescent
public import TorusAtlas

/-! # Tosatti, Example 3.13 on all compact one-dimensional complex tori -/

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


theorem flat_curve_flow (hb : IsKahler b) (he : ricciForm b hb = 0)
    (ha : IsKahler a) :
    firstChernClass a ha = 0 ∧ flowTime a = ⊤ ∧
    ∃ w, IsForwardMaximal a w ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
      classOf 1 X (w t) = classOf 1 X a ∧ flowVol ha w t = kahlerMetricVolume ha := by
  have hc : firstChernClass a ha = 0 := by
    rw [firstChernClass_eq ha hb,firstChernClass,he,map_zero,smul_zero]
  have ht : flowTime a = ⊤ := by
    apply flowTime_of_class_test ha
    intro t _
    rw [hc,smul_zero,sub_zero]
    exact iff_of_true ⟨a,ha,rfl⟩ ENNReal.ofReal_lt_top
  obtain ⟨w,hw⟩ := forward_solution_at ha ht
  refine ⟨hc,ht,w,hw,?_⟩
  intro t ht'
  have h := hw.2.1.class_eq ha ht' ENNReal.ofReal_lt_top
  rw [hc,smul_zero,sub_zero] at h
  exact ⟨h,(flowVol_eq ha (hw.2.1.kahler_at_time ht' ENNReal.ofReal_lt_top)).trans
    (hw.2.1.volume_constant_of_firstChern_zero ha hc ht' ENNReal.ofReal_lt_top)⟩

/-- Choose any Euclidean scale. The descended metric is fixed before the
initial Kähler metric of the flow, which need not be flat. -/
theorem torus_flow (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)]
    (r : ℝ) (hr : 0 < r) :
    ∃ (b : ↥(closedForms 1 (ℂ ⧸ Λ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (ℂ ⧸ Λ)) z, z ∈ e.val.target → metricMatrix b e z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 ∧
      ∀ (a : ↥(closedForms 1 (ℂ ⧸ Λ))) (ha : IsKahler a),
        firstChernClass a ha = 0 ∧ flowTime a = ⊤ ∧
        ∃ w, IsForwardMaximal a w ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
          classOf 1 (ℂ ⧸ Λ) (w t) = classOf 1 (ℂ ⧸ Λ) a ∧
          flowVol ha w t = kahlerMetricVolume ha := by
  obtain ⟨b,hb,hm,he⟩ := exists_flat_metric (Torus.change Λ) r hr
  exact ⟨b,hb,hm,he,fun _ ha ↦ flat_curve_flow hb he ha⟩

end KAWA
