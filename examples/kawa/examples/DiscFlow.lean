module

public import CurveExpand
public import DiscMetric

/-! # Example 3.14, all cocompact torsion-free holomorphic disk actions -/

public section
noncomputable section
namespace KAWA.Disc
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 1 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (Γ : Type*) [Group Γ] [MulAction Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain] [CompactSpace (Surface Γ)]
  [IsMulTorsionFree Γ]


theorem disc_flow (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) (Metric.ball (0 : ℂ) 1)) :
    letI := continuous_action Γ hh
    letI := free Γ
    letI := manifold Γ hh
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b ∧
      ∀ (a : ↥(closedForms 1 (Surface Γ))) (ha : IsKahler a),
      letI := moduleTopology ℝ (H11 1 (Surface Γ))
    (2 * Real.pi) • firstChernClass a ha = (-2 : ℝ) • classOf 1 (Surface Γ) b ∧
    ∃ r : ℝ, 0 < r ∧ classOf 1 (Surface Γ) a = r • classOf 1 (Surface Γ) b ∧
      (∀ t : ℝ, 0 ≤ t → classOf 1 (Surface Γ) a - (2 * Real.pi * t) • firstChernClass a ha ∈ kahlerCone 1 (Surface Γ)) ∧
      flowTime a = ⊤ ∧
      ∃ w, IsForwardMaximal a w ⊤ ∧
        (∀ t : ℝ, 0 ≤ t → classOf 1 (Surface Γ) (w t) = (r + 2*t) • classOf 1 (Surface Γ) b ∧
          flowVol ha w t = (r + 2*t) * kahlerMetricVolume hb) ∧
        0 < 2 * kahlerMetricVolume hb ∧
        Tendsto (fun t ↦ flowVol ha w t / t) atTop (𝓝 (2 * kahlerMetricVolume hb)) ∧
        Tendsto (fun t ↦ classOf 1 (Surface Γ) (t⁻¹ • w t)) atTop
          (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha)) := by
  let := continuous_action Γ hh
  let := free Γ
  let := manifold Γ hh
  obtain ⟨b,hb,hl,hm,hr⟩ := metric Γ hh
  exact ⟨b,hb,hl,hm,hr,fun _ ha ↦ negative_curve_expansion hb hr ha⟩

end KAWA.Disc
