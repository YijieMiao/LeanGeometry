module

public import DiscFlow
public import BiholoRicci
public import VolumeTransfer

/-! # KAWA Example 3.14 transported to a biholomorphic compact curve -/

public section
noncomputable section
namespace KAWA.Disc
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold J ω X] [CompactSpace X] [T2Space X]

variable (Γ : Type*) [Group Γ] [MulAction Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain] [CompactSpace (Surface Γ)] [IsMulTorsionFree Γ]

/-- The limiting linear volume coefficient is twice the volume of the
hyperbolic metric on the given disk quotient. -/
theorem disc_flow_transfer (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) (Metric.ball (0 : ℂ) 1)) :
    letI := continuous_action Γ hh
    letI := free Γ
    letI := manifold Γ hh
    ∀ g : Diffeomorph J J X (Surface Γ) ω,
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      (∀ (f : Chart 1 (Surface Γ)) z, z ∈ f.val.target →
        b.val f z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (f : Chart 1 (Surface Γ)) z, z ∈ f.val.target →
        metricMatrix b f z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b ∧
      (∀ (e : Chart 1 X) (f : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        g (e.val.symm z) ∈ f.val.source → ∀ u v : V,
        (biholoPull g b).val e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
          ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v]) ∧
      ricciForm (biholoPull g b) (biholoPull_kahler g hb) = (-2 : ℝ) • biholoPull g b ∧
      kahlerMetricVolume (biholoPull_kahler g hb) = kahlerMetricVolume hb ∧
      ∀ (a : ↥(closedForms 1 X)) (ha : IsKahler a),
      letI := moduleTopology ℝ (H11 1 X)
      (2 * Real.pi) • firstChernClass a ha = (-2 : ℝ) • classOf 1 X (biholoPull g b) ∧
      ∃ r : ℝ, 0 < r ∧ classOf 1 X a = r • classOf 1 X (biholoPull g b) ∧
        (∀ t : ℝ, 0 ≤ t → classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha ∈
          kahlerCone 1 X) ∧
        flowTime a = ⊤ ∧
        ∃ w, IsForwardMaximal a w ⊤ ∧
          (∀ t : ℝ, 0 ≤ t → classOf 1 X (w t) = (r + 2*t) • classOf 1 X (biholoPull g b) ∧
            flowVol ha w t = (r + 2*t) * kahlerMetricVolume hb) ∧
          0 < 2 * kahlerMetricVolume hb ∧
          Tendsto (fun t ↦ flowVol ha w t / t) atTop (𝓝 (2 * kahlerMetricVolume hb)) ∧
          Tendsto (fun t ↦ classOf 1 X (t⁻¹ • w t)) atTop
            (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha)) := by
  let := continuous_action Γ hh
  let := free Γ
  let := manifold Γ hh
  intro g
  let : ConnectedSpace X := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨b,hb,hl,hm,hr⟩ := metric Γ hh
  have hk := biholoPull_kahler g hb
  have he := biholoPull_einstein g hb hr
  have hv := biholoPull_volume g hb
  refine ⟨b,hb,hl,hm,hr,fun e f _ hz hx ↦ biholoPull_eval g b e f hz hx,
    he,hv,?_⟩
  intro a ha
  have hc := negative_curve_expansion hk he ha
  rw [hv] at hc
  exact hc

end KAWA.Disc
