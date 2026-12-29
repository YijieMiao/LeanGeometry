import KAWASection35
import Mathlib.Util.AssertNoSorry

/-! # Public applications from the three topological hypotheses -/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics KAWA.Disc
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 2600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped ENNReal
local notation "P" => OnePoint ℂ
open KAWA.Sphere

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
  [CompactSpace X] [T2Space X]

private def expectedDisk {k : ℕ} [NeZero k] (e : X ≃ₜ GenusSurface k) : Prop :=
    let Γ := (FundamentalGroup X (e.symm (vertexPoint k)))ᵐᵒᵖ
    ∃ _ : MulAction Γ Domain, ∃ _ : IsCancelSMul Γ Domain,
    ∃ _ : ProperlyDiscontinuousSMul Γ Domain, ∃ _ : CompactSpace (Surface Γ),
    ∃ hh : ∀ γ : Γ, DifferentiableOn ℂ (Disc.action γ) (Metric.ball (0 : ℂ) 1),
    let _ := continuous_action Γ hh
    let _ := manifold Γ hh
    (∀ γ : Γ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv (Disc.action γ) z‖ * (1 - ‖z‖ ^ 2) = 1 - ‖Disc.action γ z‖ ^ 2) ∧
    ∃ g : Diffeomorph J J X (Surface Γ) ω,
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
      let _ := moduleTopology ℝ (H11 1 X)
      (2 * Real.pi) • firstChernClass a ha = (-2 : ℝ) • classOf 1 X (biholoPull g b) ∧
      ∃ r : ℝ, 0 < r ∧ classOf 1 X a = r • classOf 1 X (biholoPull g b) ∧
        (∀ t : ℝ, classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha =
          (r + 2*t) • classOf 1 X (biholoPull g b)) ∧
        (∀ t : ℝ, 0 ≤ t → classOf 1 X a - (2 * Real.pi * t) • firstChernClass a ha ∈
          kahlerCone 1 X) ∧
        flowTime a = ⊤ ∧
        ∃ w, IsForwardMaximal a w ⊤ ∧
          (∀ t : ℝ, 0 ≤ t → classOf 1 X (w t) = (r + 2*t) • classOf 1 X (biholoPull g b) ∧
            flowVol ha w t = (r + 2*t) * kahlerMetricVolume hb) ∧
          0 < 2 * kahlerMetricVolume hb ∧
          Tendsto (fun t ↦ flowVol ha w t / t) atTop (𝓝 (2 * kahlerMetricVolume hb)) ∧
          Tendsto (fun t ↦ classOf 1 X (t⁻¹ • w t)) atTop
            (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha))

example {k : ℕ} [NeZero k] (e : X ≃ₜ GenusSurface k) (hk : 2 ≤ k) : expectedDisk e :=
  example_3_14 e hk

assert_no_sorry KAWA.Uni.example_3_14
#print axioms KAWA.Uni.example_3_14

end KAWA.Uni
