module

public import KawaQin.FlowVolume
import Mathlib.Topology.Order.DenselyOrdered

/-! # The volume criterion for finite-time collapse, KAWA §4 -/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff

private theorem endpoint_pos_iff {T : ℝ} (hT : 0 < T) {v : ℝ → ℝ}
    (hc : Continuous v) (hp : ∀ t ∈ Ico 0 T, 0 < v t) :
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ v t) ↔ 0 < v T := by
  constructor
  · rintro ⟨C,hC,h⟩
    have hsub := closure_minimal (s := Ico 0 T) (t := {t | C⁻¹ ≤ v t})
      (fun t ht ↦ h t ht) (isClosed_le continuous_const hc)
    rw [closure_Ico hT.ne] at hsub
    exact lt_of_lt_of_le (inv_pos.mpr hC) (hsub (right_mem_Icc.mpr hT.le))
  · intro ht
    obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
    have hx' : 0 < v x := by
      rcases hx.2.eq_or_lt with he | he
      · exact he.symm ▸ ht
      · exact hp x ⟨hx.1,he⟩
    refine ⟨(v x)⁻¹, inv_pos.mpr hx', fun t hs ↦ ?_⟩
    rw [inv_inv]
    exact hmin (Ico_subset_Icc_self hs)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

namespace IsKahlerRicciFlow

/-- A continuous extension of the volume to the closed interval, using any
representative of the limiting class. No terminal metric is postulated. -/
theorem continuous_volume_extension (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hb : classOf n X b = classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀) :
    ∃ v : ℝ → ℝ, Continuous v ∧
      (∀ (t : ℝ) (ht : t ∈ Ico 0 T), v t = kahlerMetricVolume (hw.2.2.choose t ht)) ∧
      v T = topPowerIntegral h₀ b / (n.factorial : ℝ) := by
  let a := -ricciVolume (kahlerVolume w₀ h₀)
  have ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀) := by
    unfold a
    rw [← neg_one_smul ℝ (ricciVolume _), map_smul, neg_one_smul, ricciVolume_class h₀]
  obtain ⟨p, -, he⟩ := topPowerIntegral_polynomial h₀ w₀ a
  have hr (t : ℝ) : classOf n X (w₀ + t • a) =
      classOf n X w₀ - (2 * Real.pi * t) • firstChernClass w₀ h₀ := by
    rw [map_add, map_smul, ha, smul_neg, smul_smul, mul_comm t, sub_eq_add_neg]
  refine ⟨fun t ↦ p.eval t / (n.factorial : ℝ), p.continuous.div_const _, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [he, topPowerIntegral_eq_of_class_eq h₀ ((hr t).trans (hw.class_eq h₀ ht).symm),
      topPowerIntegral_eq_volume h₀ (hw.2.2.choose t ht), mul_div_cancel_left₀ _ (factorial_pos_real n).ne']
    rfl
  · dsimp only
    rw [he, topPowerIntegral_eq_of_class_eq h₀ ((hr T).trans hb.symm)]

/-- Page 27, the noncollapse criterion for arbitrary finite positive time.
Here b represents the terminal class, with the single factor 2π on c₁. -/
theorem noncollapsed_iff_topPower_pos (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T)
    (h₀ : IsKahler w₀)
    (hb : classOf n X b = classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : t ∈ Ico 0 T),
      C⁻¹ ≤ kahlerMetricVolume (hw.2.2.choose t ht)) ↔ 0 < topPowerIntegral h₀ b := by
  obtain ⟨v,hc,he,hend⟩ := hw.continuous_volume_extension h₀ hb
  have hi : (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : t ∈ Ico 0 T),
      C⁻¹ ≤ kahlerMetricVolume (hw.2.2.choose t ht)) ↔
        (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ v t) :=
    exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦
      forall_congr' fun ht ↦ by rw [he t ht]
  rw [hi, ← div_pos_iff_of_pos_right (factorial_pos_real n), ← hend]
  cases isEmpty_or_nonempty X with
  | inl h =>
    have hz : ∀ t ∈ Ico 0 T, v t = 0 := by
      intro t ht
      rw [he t ht, kahlerMetricVolume, MeasureTheory.integral_of_isEmpty]
    have hsub := closure_minimal (s := Ico 0 T) (t := {t | v t = 0})
      (fun t ht ↦ hz t ht) (isClosed_eq hc continuous_const)
    rw [closure_Ico hT.ne] at hsub
    have hzero : v T = 0 := hsub (right_mem_Icc.mpr hT.le)
    rw [hzero, lt_self_iff_false, iff_false]
    rintro ⟨C,hC,hb'⟩
    exact (inv_pos.mpr hC).not_ge ((hb' 0 ⟨le_rfl,hT⟩).trans_eq (hz _ ⟨le_rfl,hT⟩))
  | inr h =>
    exact endpoint_pos_iff hT hc fun t ht ↦ (he _ ht).symm ▸ kahlerMetricVolume_pos _

/-- The complementary criterion includes the empty manifold. -/
theorem collapsed_iff_topPower_zero (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T)
    (h₀ : IsKahler w₀)
    (hb : classOf n X b = classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : t ∈ Ico 0 T),
      C⁻¹ ≤ kahlerMetricVolume (hw.2.2.choose t ht)) ↔ topPowerIntegral h₀ b = 0 := by
  obtain ⟨v,hc,he,hend⟩ := hw.continuous_volume_extension h₀ hb
  have hsub := closure_minimal (s := Ico 0 T) (t := {t | 0 ≤ v t})
    (fun t ht ↦ (kahlerMetricVolume_nonneg _).trans_eq (he t ht).symm)
    (isClosed_le continuous_const hc)
  rw [closure_Ico hT.ne] at hsub
  have hp : 0 ≤ v T := hsub (right_mem_Icc.mpr hT.le)
  rw [hend, le_div_iff₀ (factorial_pos_real n), zero_mul] at hp
  rw [hw.noncollapsed_iff_topPower_pos hT h₀ hb, not_lt]
  exact ⟨fun h ↦ le_antisymm h hp, fun h ↦ h.le⟩

end IsKahlerRicciFlow
end KAWA
