module

public import SectionEquation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# The class beyond the maximal time is not even nef

This gives a domain failure for (2.4) at the representative printed in
Theorem 4.3, in addition to the counterexample for the volume criterion.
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


theorem not_nef_after_time (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T))
    {S : ℝ} (hs : T < S) : ¬ IsNef n X (classOf n X (b - S • ricciForm b hb)) := by
  obtain ⟨ht,_,_,hk⟩ := finite_endpoint hb hw
  intro h
  let r := S / T
  have hr : 1 < r := (one_lt_div ht).mpr hs
  have hp := zero_lt_one.trans hr
  have hβ : (r - 1) • classOf n X b ∈ kahlerCone n X :=
    ⟨(r - 1) • b,hb.smul (sub_pos.mpr hr),map_smul _ _ _⟩
  have H := nef_add_kahler n X _ _ h hβ
  have he : b - S • ricciForm b hb + (r - 1) • b = r • (b - T • ricciForm b hb) := by
    rw [smul_sub,smul_smul,show r * T = S from div_mul_cancel₀ _ ht.ne']
    module
  rw [← map_smul,← map_add,he,map_smul,finite_representative_class hb] at H
  obtain ⟨u,hu,hu'⟩ := H
  exact hk ⟨r⁻¹ • u,hu.smul (inv_pos.mpr hp),by rw [map_smul,hu',inv_smul_smul₀ hp.ne']⟩

theorem printed_class_not_nef (hb : IsKahler b) (hw : IsForwardMaximal b w (ENNReal.ofReal T)) :
    ¬ IsNef n X (classOf n X (b - (2 * Real.pi * T) • ricciForm b hb)) :=
  not_nef_after_time hb hw (lt_mul_of_one_lt_left (finite_endpoint hb hw).1
    (by linarith [Real.two_le_pi]))

end KAWA
