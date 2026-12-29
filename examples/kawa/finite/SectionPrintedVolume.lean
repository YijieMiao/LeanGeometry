module

public import SectionBlowup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # KAWA §4.2, a counterexample to the printed volume criterion on p. 27 -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


/-- The class 2a − b collapses, but the incorrectly scaled square is strictly positive. -/
theorem printed_volume_counterexample :
    let T := 1 / (4 * Real.pi)
    ∃ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) (w : ℝ → ↥(closedForms 2 Surface)),
      classOf 2 Surface p = (2 : ℝ) • a - b ∧
      0 < T ∧ flowTime p = ENNReal.ofReal T ∧ IsForwardMaximal p w (ENNReal.ofReal T) ∧
      Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 0) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      topPowerIntegral hp (p - T • ricciForm p hp) = 0 ∧
      0 < topPowerIntegral hp (p - (2 * Real.pi * T) • ricciForm p hp) := by
  let T := 1 / (4 * Real.pi)
  let p := representative 2 (-1)
  have hp : IsKahler p := representative_kahler (by norm_num)
  have hc := representative_class 2 (-1)
  obtain ⟨_,_,_,_,ht,he,w,hw,_,hl,_⟩ := blowup_flow p hp hc
  obtain ⟨hT,_,hv⟩ := hl (by norm_num)
  rw [hT] at ht he hw hv
  simp only [show (2:ℝ) + -1 = 1 by norm_num] at ht he hw hv
  obtain ⟨_,_,_,hlim,_,_,hn,_⟩ := noncollapse_at_finite_time hp hw
  have hz := tendsto_nhds_unique hlim hv
  rw [div_eq_zero_iff] at hz
  replace hz := hz.resolve_right (by norm_num)
  refine ⟨p,hp,w,?_,ht,he,hw,hv,hn.mpr hz,hz,?_⟩
  · unfold p
    rw [hc,neg_one_smul,sub_eq_add_neg]
  have hrep : classOf 2 Surface (p - (2 * Real.pi * T) • ricciForm p hp) =
      (2 - 3 * Real.pi) • a + (Real.pi - 1) • b := by
    rw [finite_representative_class hp,ray hp hc]
    unfold T
    congr 2 <;> field_simp <;> ring
  rw [square hp hrep]
  have h₁ : 0 < 2 * Real.pi - 1 := by linarith [Real.two_le_pi]
  have h₂ : 0 < 4 * Real.pi - 3 := by linarith [Real.two_le_pi]
  nlinarith [mul_pos h₁ h₂]

end KAWA.Ruled
