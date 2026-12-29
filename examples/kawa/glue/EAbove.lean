module

public import CTBarrier
public import LeanGeometry.Geometry.Kahler.PositiveVolumeMeasure
import Mathlib.Tactic.Linarith

/-! # Integrability of continuous upper envelopes with a logarithmic lower bound -/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

open MeasureTheory
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The envelope may lose its logarithmic form at a common pole. One
weak logarithmic minorant suffices for integrability in every volume. -/
theorem volume_of_minorant (hp : IsKahler p) {u w : X → WithBot ℝ}
    (hm : ∀ x, WeakModelAt n u x) (hd : Dense {x | u x ≠ ⊥}) (hw : Continuous w)
    (hle : ∀ x, u x ≤ w x) (Ω : PositiveVolume n X) :
    Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
    ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥ := by
  let : IsFiniteMeasure (positiveVolumeMeasure hp Ω) := positiveVolumeMeasure_isFiniteMeasure hp Ω
  obtain ⟨hi,ha⟩ := weakModel_volume hp hm hd Ω
  have hf : ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥ :=
    ha.mono fun x hx ↦ (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hx) (hle x)).ne'
  refine ⟨?_,hf⟩
  have hmeas : Measurable (fun x ↦ (w x).unbotD 0) := by
    have he : (fun x ↦ (w x).unbotD 0) = Real.log ∘ singularExp ∘ w := by
      funext x
      rcases eq_or_ne (w x) ⊥ with h|h
      · simp [h,singularExp_bot]
      obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp h
      simp [← hs,singularExp_coe]
    rw [he]
    exact (continuous_singularExp_of_upperSemicontinuous hw.upperSemicontinuous
      (fun _ _ ↦ hw.continuousAt)).measurable.log
  obtain ⟨a,ha'⟩ := (isCompact_range hw).bddAbove
  let B := a.unbotD 0
  have hb : a ≤ ↑B := by
    rcases eq_or_ne a ⊥ with h|h
    · rw [h]; exact bot_le
    obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp h
    simp [B,← hs]
  refine (hi.norm.add (integrable_const |B|)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ha,hf] with x hu hw'
  have h₁ := hle x
  have h₂ : w x ≤ ↑B := le_trans (ha' (mem_range_self _)) hb
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hu
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hw'
  simp only [← hs,← hr,WithBot.coe_le_coe,WithBot.unbotD_coe,Pi.add_apply,Real.norm_eq_abs] at h₁ h₂ ⊢
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs r,abs_nonneg B]
  · linarith [le_abs_self B,abs_nonneg r]

end KAWA.CT
