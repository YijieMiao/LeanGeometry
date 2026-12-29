module

public import SectionCorrection
public import RuledCorrection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# KAWA Example 4.2, the flow and the exceptional period

Use the actual noncollapsed branch of Example 3.16, the endpoint
realization and the uniform volume test with one common solution.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter Blowup
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- Calculation for every representative of the initial class in Example 4.2. -/
theorem example_4_2_flow (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    (h : classOf 2 Surface p = (4 : ℝ) • a - b) :
    letI := moduleTopology ℝ (H11 2 Surface)
    let T := 1 / (2 * Real.pi)
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧
    classOf 2 Surface (p - T • ricciForm p hp) = a ∧
    period false (p - T • ricciForm p hp) = 0 ∧
    topPowerIntegral hp (p - T • ricciForm p hp) = 1 ∧
    IsNefAndBig hp a ∧ a ∉ kahlerCone 2 Surface ∧
    ∃ w, IsForwardMaximal p w (ENNReal.ofReal T) ∧
      Tendsto (fun t ↦ classOf 2 Surface (w t)) (𝓝[<] T) (𝓝 a) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      (∀ t ∈ Ico 0 T, period false (w t) = 1 - 2 * Real.pi * t) ∧
      Tendsto (fun t ↦ period false (w t)) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 (1/2)) ∧
      (singularitySet w T).Nonempty ∧
      (∃ r : ℝ, 0 < r ∧ a + r • firstChernClass p hp = classOf 2 Surface p ∧
        T = r / (2 * Real.pi)) := by
  let := moduleTopology ℝ (H11 2 Surface)
  let T := 1 / (2 * Real.pi)
  have hc : classOf 2 Surface p = (4 : ℝ) • a + (-1 : ℝ) • b := by
    rw [neg_one_smul, ← sub_eq_add_neg,h]
  obtain ⟨_,_,_,_,ht,he,w,hw,hflow,_,hn⟩ := blowup_flow p hp hc
  obtain ⟨hT,_,hv,_⟩ := hn (by norm_num)
  have hα := (terminal_class hp hc).2 (by norm_num)
  unfold time at hα
  rw [hT] at ht he hw hflow hv hα
  simp only [neg_neg,show (4 : ℝ) + 3 * (-1) = 1 by norm_num,one_smul,one_pow] at ht he hw hflow hv hα
  obtain ⟨heq,_,hk,_,hvol,hbig,_⟩ := noncollapse_at_finite_time hp hw
  rw [hα] at heq hk hbig
  have hrep : classOf 2 Surface (p - T • ricciForm p hp) = (1 : ℝ) • a + (0 : ℝ) • b := by
    rw [one_smul,zero_smul,add_zero]
    exact heq
  have hsq : topPowerIntegral hp (p - T • ricciForm p hp) = 1 := by
    simpa only [one_pow,zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero] using square hp hrep
  have hpos := hvol.mpr (hsq.symm ▸ (zero_lt_one : (0 : ℝ) < 1))
  have hlim := (finite_class_limit_iff hp hw).mpr hα
  have hperiod (t : ℝ) (hmem : t ∈ Ico 0 T) : period false (w t) = 1 - 2 * Real.pi * t := by
    rw [(periods (hflow t hmem).1).1]
    ring
  refine ⟨ht,he,heq,by simpa only [neg_zero] using (periods hrep).1,
    hsq,hbig.mp hpos,hk,w,hw,hlim,hpos,hperiod,?_,hv,(corollary_4_8 hp hw).1,?_⟩
  · have hc' : Continuous (fun t : ℝ ↦ 1 - 2 * Real.pi * t) := by fun_prop
    have hz : 1 - 2 * Real.pi * T = 0 := by
      rw [show T = 1 / (2 * Real.pi) from rfl,mul_div_cancel₀ _
        (mul_ne_zero two_ne_zero Real.pi_ne_zero),sub_self]
    have hcT : Tendsto (fun t : ℝ ↦ 1 - 2 * Real.pi * t) (𝓝[<] T) (𝓝 0) := by
      simpa only [hz] using (hc'.tendsto T).mono_left nhdsWithin_le_nhds
    apply hcT.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
      with t h₁ h₂
    exact (hperiod t ⟨le_of_lt h₂,h₁⟩).symm
  · obtain ⟨hr,hs,_⟩ := shift_of_finite_limit hp hp hw hlim
    refine ⟨_,hr,hs,?_⟩
    rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- The required class is inhabited by an explicit Kähler metric. -/
theorem example_4_2_initial :
    ∃ p : ↥(closedForms 2 Surface), IsKahler p ∧ classOf 2 Surface p = (4 : ℝ) • a - b := by
  refine ⟨representative 4 (-1),representative_kahler (by norm_num),?_⟩
  rw [representative_class,neg_one_smul,sub_eq_add_neg]

end KAWA.Ruled
