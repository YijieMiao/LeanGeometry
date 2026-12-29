module

public import TorusFlow
public import BiholoRicci
public import VolumeTransfer

/-! # KAWA Example 3.13 transported to a biholomorphic compact curve -/

public section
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

/-- Any Euclidean scale on the given torus supplies a flat reference metric.
The conclusion holds for every Kähler initial datum on the original curve. -/
theorem torus_flow_transfer (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)]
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
          classOf 1 X (w t) = classOf 1 X a ∧ flowVol ha w t = kahlerMetricVolume ha := by
  obtain ⟨b,hb,hm,he⟩ := exists_flat_metric (Torus.change Λ) r hr
  have h : ricciForm b hb = (0 : ℝ) • b := by rw [he,zero_smul]
  have he' := biholoPull_einstein g hb h
  rw [zero_smul] at he'
  exact ⟨b,hb,hm,he,fun e f _ hz hx ↦ biholoPull_eval g b e f hz hx,
    he',biholoPull_volume g hb,fun _ ha ↦ flat_curve_flow (biholoPull_kahler g hb) he' ha⟩

end KAWA
