module

public import KawaQin.VolumeNormalization
public import KawaQin.Potential
import KawaQin.ComponentTrace

/-!
# KAWA Proposition 6.4

We solve a scalar Poisson equation on each component. The resulting
representative has constant trace there. Its trace vanishes under the
volume bound, and the strict variation argument kills the representative.
No dimension restriction or additional topological assumption is needed.
-/

public section
namespace KAWA
open scoped Manifold ContDiff ENNReal
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

/-- Rigidity of any Kähler ray with bounded volume. -/
theorem class_zero_of_bounded_kahler_ray (h₀ : IsKahler w₀)
    (hk : ∀ t : ℝ, 0 ≤ t → classOf n X (w₀ + t • a) ∈ kahlerCone n X)
    {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w₀ + t • a) ≤ C) :
    classOf n X a = 0 := by
  obtain ⟨u, hu⟩ := exists_componentwise_constant_trace h₀ a
  let b := a - ddC n X u
  have hb : classOf n X b = classOf n X a := by
    exact ((class_eq_iff n X a b).mpr ⟨u, (sub_add_cancel a (ddC n X u)).symm⟩).symm
  have he (t : ℝ) : classOf n X (w₀ + t • b) = classOf n X (w₀ + t • a) := by
    rw [map_add, map_add, map_smul, map_smul, hb]
  have hz : b = 0 := by
    refine zero_of_bounded_kahler_ray_constant_trace h₀ ?_ (C := C) ?_ hu
    · intro t ht
      rw [he]
      exact hk t ht
    · intro t ht
      rw [topPowerIntegral_eq_of_class_eq h₀ (he t)]
      exact hC t ht
  rw [← hb, hz, map_zero]

namespace IsKahlerRicciFlowOn

/-- Proposition 6.4. Volume is measured by the real Riemannian metric. -/
theorem bounded_volume_iff_firstChern_zero (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      kahlerMetricVolume (hw.kahler_at_time ht ENNReal.ofReal_lt_top) ≤ C) ↔
        firstChernClass w₀ h₀ = 0 := by
  constructor
  · rintro ⟨C, _, hC⟩
    let a := -ricciVolume (kahlerVolume w₀ h₀)
    have ha : classOf n X a = -((2 * Real.pi) • firstChernClass w₀ h₀) := by
      unfold a
      rw [← neg_one_smul ℝ (ricciVolume _), map_smul, neg_one_smul, ricciVolume_class h₀]
    obtain ⟨hk, hb⟩ := hw.ray_control_of_volume_bound h₀ ha hC
    have h := class_zero_of_bounded_kahler_ray h₀ hk hb
    rw [ha, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  · intro hc
    refine ⟨kahlerMetricVolume h₀ + 1, add_pos_of_nonneg_of_pos
      (kahlerMetricVolume_nonneg h₀) zero_lt_one, fun t ht ↦ ?_⟩
    rw [hw.volume_constant_of_firstChern_zero h₀ hc ht ENNReal.ofReal_lt_top]
    exact le_add_of_nonneg_right zero_le_one

/-- The identical criterion in real de Rham cohomology. -/
theorem bounded_volume_iff_deRham_firstChern_zero (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      kahlerMetricVolume (hw.kahler_at_time ht ENNReal.ofReal_lt_top) ≤ C) ↔
        h11ToDeRham n X (firstChernClass w₀ h₀) = 0 := by
  rw [hw.bounded_volume_iff_firstChern_zero h₀, ← map_zero (h11ToDeRham n X),
    (h11ToDeRham_injective h₀).eq_iff]

/-- With the convention Vol = ∫ ωⁿ used in the proof on p. 79. -/
theorem bounded_topPower_iff_deRham_firstChern_zero (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w t) ≤ C) ↔
      h11ToDeRham n X (firstChernClass w₀ h₀) = 0 :=
  (hw.bounded_topPower_iff_bounded_volume h₀).trans
    (hw.bounded_volume_iff_deRham_firstChern_zero h₀)

end IsKahlerRicciFlowOn
end KAWA
