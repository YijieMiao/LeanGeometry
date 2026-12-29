import UniClassify
import UniDiskQuotient
import UniDiscTransfer
import SphereTransport
import TorusTransfer
import TorusExamples
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# KAWA §3.5, Examples 3.12–3.14 from topological genus

The model and the reference class precede the arbitrary initial datum.
Here `e` identifies only the underlying topological surface. The proofs
construct the holomorphic realizations for the actual complex structure.
-/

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

/-- Example 3.12. On a topological two-sphere every initial class becomes
zero at its maximal time, with volume tending to zero. -/
theorem example_3_12 (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ g : Diffeomorph J J X P ω, ∀ (p : ↥(closedForms 1 X)) (hp : IsKahler p),
    let b := biholoPull g fubiniStudy
    let hb := biholoPull_kahler g fubiniStudy_kahler
    topPowerIntegral hb b = 2*Real.pi ∧ kahlerMetricVolume hb = 2*Real.pi ∧
    ricciForm b hb = (2 : ℝ) • b ∧
    (2*Real.pi) • firstChernClass p hp = (2 : ℝ) • classOf 1 X b ∧
    (2*Real.pi) • firstChernClass p hp ∈ kahlerCone 1 X ∧
    (∀ α : H11 1 X, α ∈ kahlerCone 1 X ↔ ∃ r : ℝ, 0 < r ∧ α = r • classOf 1 X b) ∧
    ∃ r : ℝ, 0 < r ∧ classOf 1 X p = r • classOf 1 X b ∧
      kahlerMetricVolume hp = r * (2 * Real.pi) ∧
      (∀ t : ℝ, classOf 1 X p - (2*Real.pi*t) • firstChernClass p hp =
        (r-2*t) • classOf 1 X b) ∧
      (∀ t : ℝ, classOf 1 X p - (2*Real.pi*t) • firstChernClass p hp ∈
        kahlerCone 1 X ↔ 0 < r-2*t) ∧
      flowTime p = ENNReal.ofReal (r/2) ∧
      classOf 1 X p - (2*Real.pi*(r/2)) • firstChernClass p hp = 0 ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal (r/2)) ∧
        (∀ t ∈ Ico 0 (r/2), classOf 1 X (w t) = (r-2*t) • classOf 1 X b ∧
          flowVol hp w t = (r-2*t) * (2*Real.pi)) ∧
        Tendsto (flowVol hp w) (𝓝[<] (r/2)) (𝓝 0) := by
  let h : P ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  obtain ⟨g⟩ := uniformize_zero (e.trans h.symm)
  exact ⟨g,fun _ hp ↦ projective_line_transport g hp⟩

/-- Example 3.13. The period lattice and the biholomorphism are independent
of the choice of Euclidean scale and of the initial Kähler metric.
For the non-isomorphic pair see `KAWA.Torus.non_biholomorphic_tori`. -/
theorem example_3_13 (e : X ≃ₜ Circle × Circle) :
    ∃ Λ : AddSubgroup ℂ, ∃ _ : DiscreteTopology Λ, ∃ _ : CompactSpace (ℂ ⧸ Λ),
      IsZLattice ℝ Λ.toIntSubmodule ∧ Module.finrank ℤ Λ.toIntSubmodule = 2 ∧
      ∃ g : Diffeomorph J J X (ℂ ⧸ Λ) ω, ∀ r : ℝ, 0 < r →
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
          classOf 1 X (w t) = classOf 1 X a ∧ flowVol ha w t = kahlerMetricVolume ha := by
  obtain ⟨Λ,hd,hc,hl,hr,⟨g⟩⟩ := uniformize_one e
  exact ⟨Λ,hd,hc,hl,hr,g,torus_flow_transfer Λ g⟩

/-- Simultaneous isometry and flow formula on the compact quotient. -/
theorem disk_isometry_flow (Γ : Type*) [Group Γ] [MulAction Γ Domain]
    [IsCancelSMul Γ Domain] [ProperlyDiscontinuousSMul Γ Domain] [CompactSpace (Surface Γ)]
    (hh : ∀ γ : Γ, DifferentiableOn ℂ (Disc.action γ) (Metric.ball (0 : ℂ) 1)) :
    letI := continuous_action Γ hh
    letI := manifold Γ hh
    ∀ _f : Diffeomorph J J X (Surface Γ) ω,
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
      letI := moduleTopology ℝ (H11 1 X)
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
            (𝓝 ((-(2 * Real.pi)) • firstChernClass a ha)) := by
  let := continuous_action Γ hh
  let := manifold Γ hh
  intro g
  refine ⟨?_,g,?_⟩
  · intro γ z hz
    exact disc_schwarz_pick (hh γ) (hh γ⁻¹) (action_mapsTo Γ γ)
      (action_mapsTo Γ γ⁻¹) (action_leftInvOn Γ γ) hz
  obtain ⟨b,hb,hl,hm,hr,he,hRic,hv,ha⟩ := disc_flow_free Γ hh g
  refine ⟨b,hb,hl,hm,hr,he,hRic,hv,?_⟩
  intro a h
  obtain ⟨h₁,r,h₂,h₃,rest⟩ := ha a h
  refine ⟨h₁,r,h₂,h₃,?_,rest⟩
  intro t
  rw [class_ray_einstein (biholoPull_kahler g hb) h hRic h₃,neg_mul,sub_neg_eq_add]


/-- The simultaneous disk realization, descent and flow conclusion at a basepoint. -/
def diskResult (x : X) : Prop :=
    let Γ := (FundamentalGroup X x)ᵐᵒᵖ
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

/-- Example 3.14. The acting group is the opposite fundamental group.
The differential equality expresses isometry of the Poincaré metric. -/
theorem example_3_14 {k : ℕ} [NeZero k] (e : X ≃ₜ GenusSurface k) (hk : 2 ≤ k) :
    diskResult (e.symm (vertexPoint k)) := by
  let x := e.symm (vertexPoint k)
  let Γ := (FundamentalGroup X x)ᵐᵒᵖ
  let : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  let := scalarCharted X
  let := scalarManifold X
  obtain ⟨E⟩ := uniformize_higher e hk
  let A := diskAction x E
  let F := diskAction_free x E
  let D := diskAction_proper x E
  have hh := diskAction_analytic x E
  let := continuous_action Γ hh
  let := manifold Γ hh
  obtain ⟨hc,g,_⟩ := disk_quotient x E
  unfold diskResult
  refine Exists.intro A ?_
  refine Exists.intro F ?_
  refine Exists.intro D ?_
  refine Exists.intro hc ?_
  exact Exists.intro hh (disk_isometry_flow Γ hh g)

end KAWA.Uni
