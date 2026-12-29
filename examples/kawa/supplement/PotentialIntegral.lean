module

public import LeanGeometry.KahlerRicciFlow.TerminalMetric
public import LeanGeometry.Geometry.Complex.ParameterIntegral

/-!
# Spatial derivatives of the normalized potential

KAWA §3.4, (3.12). Differentiate the time integral in Lemma 3.3
on a compact subinterval. Every derivative is bounded using only the
corresponding derivative of the logarithmic density ratio.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem flowPotential_spatial_integral (hw : IsKahlerRicciFlow b w T)
    (Ω : PositiveVolume n X) {t : ℝ} (ht : t ∈ Ico 0 T)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (j : ℕ) :
    iteratedFDeriv ℝ j (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z =
      ∫ s in (0 : ℝ)..t, iteratedFDeriv ℝ j (kahlerLog (w s) Ω ∘ e.val.symm) z := by
  have hs : uIcc 0 t ⊆ Ico (0 : ℝ) T := by
    rw [uIcc_of_le ht.1]
    exact fun _ h ↦ ⟨h.1,h.2.trans_lt ht.2⟩
  have he : (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) =
      fun y ↦ ∫ s in (0 : ℝ)..t, kahlerLog (w s) Ω (e.val.symm y) :=
    funext fun y ↦ flowPotential_apply _ _ _ ht _
  rw [he]
  apply iteratedFDeriv_parameterIntegral (fun s ↦ kahlerLog (w s) Ω ∘ e.val.symm)
    e.val.open_target _ _ j hz
  · intro s h y hy
    exact (smooth_in_chart ⟨_,kahlerLog_smooth hw.2.2.choose Ω s (hs h)⟩ e hy).contDiffWithinAt
  · exact fun k ↦ (hw.1.continuousOn_iteratedFDeriv_kahlerLog hw.2.2.choose Ω e k).mono
      (fun _ h ↦ ⟨hs h.1,h.2⟩)

theorem flowPotential_spatial_bound (hw : IsKahlerRicciFlow b w T)
    (Ω : PositiveVolume n X) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (j : ℕ) {C : ℝ}
    (hc : ∀ s ∈ Ico 0 T, ‖iteratedFDeriv ℝ j (kahlerLog (w s) Ω ∘ e.val.symm) z‖ ≤ C)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖iteratedFDeriv ℝ j (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z‖ ≤ |C| * T := by
  rw [flowPotential_spatial_integral hw Ω ht e hz]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C|) ?_).trans ?_
  · intro s h
    rw [uIoc_of_le ht.1] at h
    exact (hc s ⟨h.1.le,h.2.trans_lt ht.2⟩).trans (le_abs_self C)
  · rw [sub_zero,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)

end KAWA
