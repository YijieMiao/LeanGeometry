module

public import SectionSurfaceFlow
public import SectionCollapse

/-! # Analyticity in the collapsed case and the full blowup dichotomy -/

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


theorem collapsed_singularity_analytic (hb : IsKahler b)
    (hw : IsForwardMaximal b w (ENNReal.ofReal T))
    (hn : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hb w t) :
    IsAnalyticSubvariety (Fin n → ℂ) (singularitySet w T) := by
  rw [(collapsed_finite_time hb hw hn).2.2.2.2]
  exact IsAnalyticSubvariety.univ

namespace Ruled

/-- No class condition, no volume hypothesis. -/
theorem blowup_singular_dichotomy {q : ↥(closedForms 2 Surface)}
    {v : ℝ → ↥(closedForms 2 Surface)} (hq : IsKahler q)
    (hv : IsForwardMaximal q v (ENNReal.ofReal T)) :
    IsAnalyticSubvariety (Fin 2 → ℂ) (singularitySet v T) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hq v t) ↔
        singularitySet v T = range exceptional) ∧
      (Tendsto (flowVol hq v) (𝓝[<] T) (𝓝 0) ↔ singularitySet v T = univ) := by
  have hne : range exceptional ≠ univ := by
    obtain ⟨x⟩ := offExceptional_nonempty
    exact fun h ↦ x.property (show x.val ∈ range exceptional by rw [h]; trivial)
  let N := ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hq v t
  have hz : ¬ N ↔ Tendsto (flowVol hq v) (𝓝[<] T) (𝓝 0) :=
    collapsed_iff_volume_tendsto_zero hq hv
  rw [← hz]
  by_cases hn : N
  · obtain ⟨_,_,_,_,_,_,he,hE,_⟩ := noncollapsed_surface_flow hq hv hn
    rw [he.trans hE]
    exact ⟨exceptional_analytic,iff_of_true hn rfl,iff_of_false (not_not.mpr hn) hne⟩
  · rw [(collapsed_finite_time hq hv hn).2.2.2.2]
    exact ⟨IsAnalyticSubvariety.univ,iff_of_false hn (Ne.symm hne),iff_of_true hn rfl⟩

end Ruled
end KAWA
