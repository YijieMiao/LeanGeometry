module

public import KawaQin.FlowVolume

/-! # Normalization of total volume in KAWA (6.2) -/

public section
namespace KAWA.IsKahlerRicciFlowOn

open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

/-- The top exterior power in the printed proof has total mass n! times
the Riemannian volume. Multiplying the bound by this fixed positive factor
preserves uniform boundedness for every nonnegative time. -/
theorem bounded_topPower_iff_bounded_volume (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w t) ≤ C) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
        kahlerMetricVolume (hw.kahler_at_time ht ENNReal.ofReal_lt_top) ≤ C) := by
  have hn := factorial_pos_real n
  have he (t : ℝ) (ht : 0 ≤ t) : topPowerIntegral h₀ (w t) =
      (n.factorial : ℝ) * kahlerMetricVolume (hw.kahler_at_time ht ENNReal.ofReal_lt_top) :=
    topPowerIntegral_eq_volume h₀ (hw.kahler_at_time ht ENNReal.ofReal_lt_top)
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C / (n.factorial : ℝ),div_pos hC hn,fun t ht ↦ ?_⟩
    rw [le_div_iff₀ hn,mul_comm,← he t ht]
    exact h t ht
  · rintro ⟨C,hC,h⟩
    refine ⟨(n.factorial : ℝ) * C,mul_pos hn hC,fun t ht ↦ ?_⟩
    rw [he t ht]
    exact mul_le_mul_of_nonneg_left (h t ht) hn.le

end KAWA.IsKahlerRicciFlowOn
