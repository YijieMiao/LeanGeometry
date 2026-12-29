module

import TorusTransfer
import DiscTransfer
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold J ω X] [CompactSpace X] [T2Space X]

assert_no_sorry KAWA.torus_flow_transfer
assert_no_sorry KAWA.Disc.disc_flow_transfer

example (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)]
    (g : Diffeomorph J J X (ℂ ⧸ Λ) ω) (r : ℝ) (hr : 0 < r) :
    ∃ (b : ↥(closedForms 1 (ℂ ⧸ Λ))) (hb : IsKahler b),
      (∀ (f : Chart 1 (ℂ ⧸ Λ)) z, z ∈ f.val.target → metricMatrix b f z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 ∧
      (∀ (e : Chart 1 X) (f : Chart 1 (ℂ ⧸ Λ)) z, z ∈ e.val.target →
        g (e.val.symm z) ∈ f.val.source → ∀ u v : V,
        (biholoPull g b).val e z ![u,v] = b.val f (f.val (g (e.val.symm z)))
          ![fderiv ℂ (f.val ∘ g ∘ e.val.symm) z u,fderiv ℂ (f.val ∘ g ∘ e.val.symm) z v]) ∧
      ricciForm (biholoPull g b) (biholoPull_kahler g hb) = 0 ∧
      kahlerMetricVolume (biholoPull_kahler g hb) = kahlerMetricVolume hb ∧
      ∀ (a : ↥(closedForms 1 X)) (ha : IsKahler a),
        firstChernClass a ha = 0 ∧ flowTime a = ⊤ ∧
        ∃ w, IsForwardMaximal a w ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
          classOf 1 X (w t) = classOf 1 X a ∧ flowVol ha w t = kahlerMetricVolume ha :=
  torus_flow_transfer Λ g r hr

example (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)]
    (g : Diffeomorph J J X (ℂ ⧸ Λ) ω)
    (a : ↥(closedForms 1 X)) (ha : IsKahler a) :
    flowTime a = ⊤ ∧ ∃ w, IsForwardMaximal a w ⊤ ∧
      ∀ t : ℝ, 0 ≤ t → flowVol ha w t = kahlerMetricVolume ha := by
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := torus_flow_transfer Λ g 1 zero_lt_one
  obtain ⟨_,ht,w,hw,hv⟩ := hc a ha
  exact ⟨ht,w,hw,fun t h ↦ (hv t h).2⟩

namespace Disc
variable (Γ : Type*) [Group Γ] [MulAction Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain] [CompactSpace (Surface Γ)] [IsMulTorsionFree Γ]

example (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) (Metric.ball (0 : ℂ) 1)) :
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
            (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha)) :=
  disc_flow_transfer Γ hh

example (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) (Metric.ball (0 : ℂ) 1)) :
    letI := continuous_action Γ hh
    letI := free Γ
    letI := manifold Γ hh
    ∀ _g : Diffeomorph J J X (Surface Γ) ω, ∀ (a : ↥(closedForms 1 X)) (ha : IsKahler a),
      flowTime a = ⊤ ∧ ∃ w, IsForwardMaximal a w ⊤ ∧
        ∃ L : ℝ, 0 < L ∧ Tendsto (fun t ↦ flowVol ha w t / t) atTop (𝓝 L) := by
  let := continuous_action Γ hh
  let := free Γ
  let := manifold Γ hh
  intro g a ha
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := disc_flow_transfer Γ hh g
  obtain ⟨_,_,_,_,_,ht,w,hw,_,hp,hl,_⟩ := hc a ha
  exact ⟨ht,w,hw,_,hp,hl⟩

end Disc
end KAWA
