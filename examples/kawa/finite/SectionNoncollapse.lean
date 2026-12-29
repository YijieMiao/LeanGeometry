module

public import SectionRealization
public import ClassLifespan
public import LeanGeometry.KahlerRicciFlow.NoncollapseCriterion
public import LeanGeometry.KahlerRicciFlow.SingularitySet

/-! # KAWA §4.2, the volume criterion and Corollary 4.8 at a maximal solution -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- The Ricci form itself represents the class with its factor of 2π. -/
theorem finite_representative_class (hb : IsKahler b) (T : ℝ) :
    classOf n X (b - T • ricciForm b hb) =
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb := by
  rw [map_sub,map_smul,ricciForm,ricciVolume_class hb,smul_smul,mul_comm T]

/-- KAWA p. 27 with the corrected unnormalized Ricci form. The lower bound
and the left volume limit refer to the same flow and the same endpoint. -/
theorem noncollapse_at_finite_time (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    let α := b - T • ricciForm b hb
    let c := classOf n X b - (2 * Real.pi * T) • firstChernClass b hb
    let N := ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t
    classOf n X α = c ∧ IsNef n X c ∧ c ∉ kahlerCone n X ∧
      Tendsto (flowVol hb w) (𝓝[<] T) (𝓝 (topPowerIntegral hb α / (n.factorial : ℝ))) ∧
      (N ↔ 0 < topPowerIntegral hb α) ∧ (N ↔ IsNefAndBig hb c) ∧
      (¬ N ↔ topPowerIntegral hb α = 0) ∧
      (∀ q : ↥(closedForms n X), classOf n X q = c →
        topPowerIntegral hb q = topPowerIntegral hb α) := by
  obtain ⟨ht,_,hn,hk⟩ := finite_endpoint hb hw
  let hf := hw.2.1 T ht le_rfl
  have he := finite_representative_class hb T
  have hN : (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (h : t ∈ Ico 0 T),
        C⁻¹ ≤ kahlerMetricVolume (hf.2.2.choose t h) :=
    exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦
      forall_congr' fun h ↦ by rw [flowVol_eq hb (hf.2.2.choose t h)]
  refine ⟨he,hn,hk,?_,hN.trans (hf.noncollapsed_iff_topPower_pos ht hb he),
    hN.trans (hf.noncollapsed_iff_nefAndBig ht hb),
    (not_congr hN).trans (hf.collapsed_iff_topPower_zero ht hb he),fun q hq ↦
      topPowerIntegral_eq_of_class_eq hb (hq.trans he.symm)⟩
  obtain ⟨v,hc,hv,hT⟩ := hf.continuous_volume_extension hb he
  rw [← hT]
  apply ((hc.tendsto T).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with t h h'
  have hm : t ∈ Ico 0 T := ⟨le_of_lt h',h⟩
  exact (hv t hm).trans (flowVol_eq hb (hf.2.2.choose t hm)).symm

/-- The maximality assumption alone forces both phenomena of Corollary 4.8. -/
theorem corollary_4_8 (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    let hf := hw.2.1 T (ENNReal.ofReal_pos.mp hw.1) le_rfl
    (singularitySet w T).Nonempty ∧
      limsup (fun t : ℝ ↦ ⨆ ht : t ∈ Ico 0 T, ⨆ x : X,
        (scalarCurvature (w t) (hf.2.2.choose t ht) x : EReal)) (𝓝[<] T) = ⊤ := by
  obtain ⟨ht,_,_,hk⟩ := finite_endpoint hb hw
  exact singularity_and_scalar_blowup (hw.2.1 T ht le_rfl) hb ht hk

end KAWA
