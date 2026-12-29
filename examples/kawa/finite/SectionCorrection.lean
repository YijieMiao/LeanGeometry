module

public import SectionNoncollapse

/-! # KAWA §4, the endpoint normalization in terms of the Ricci form

The class formula on p. 26 agrees with the representative on p. 33.
The expression printed on pp. 27–30 overshoots the endpoint.
-/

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

/-- The extra factor changes even the cohomology class of every finite
maximal solution. It also prevents the choice of the required volume form. -/
theorem printed_endpoint_not_limit (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    letI := moduleTopology ℝ (H11 n X)
    let α := b - (2 * Real.pi * T) • ricciForm b hb
    classOf n X α ≠ classOf n X b - (2 * Real.pi * T) • firstChernClass b hb ∧
      ¬ Tendsto (fun t ↦ classOf n X (w t)) (𝓝[<] T) (𝓝 (classOf n X α)) ∧
      ¬ ∃ Ω : PositiveVolume n X, ricciVolume Ω = -(T⁻¹ • (α - b)) := by
  let := moduleTopology ℝ (H11 n X)
  obtain ⟨ht,he,_⟩ := finite_endpoint hb hw
  have hf : classTime n X b (firstChernClass b hb) ≠ ⊤ := by
    rw [← flowTime_eq_classTime hb,he]
    exact ENNReal.ofReal_ne_top
  have hne : classOf n X (b - (2 * Real.pi * T) • ricciForm b hb) ≠
      classOf n X b - (2 * Real.pi * T) • firstChernClass b hb := by
    rw [← finite_representative_class hb T,map_sub,map_sub,map_smul,map_smul]
    intro h
    have hr : 2 * Real.pi * T = T :=
      smul_left_injective ℝ (ricci_class_nonzero hb hf) (sub_right_injective h)
    have hpi := (one_lt_two.trans_le Real.two_le_pi).trans (lt_mul_of_one_lt_left Real.pi_pos one_lt_two)
    exact (lt_mul_of_one_lt_left ht hpi).ne' hr
  exact ⟨hne, fun h ↦ hne ((finite_class_limit_iff hb hw).mp h).symm,
    printed_background_impossible hb ht hf⟩

end KAWA
