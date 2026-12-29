module

public import RuledCriterion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # KAWA Example 3.16, the maximal flow on the blowup -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


open Blowup

theorem blowup_flow (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    {x y : ℝ} (h : classOf 2 Surface p = x • a + y • b) :
    let T := min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))
    firstChernClass p hp = (3 : ℝ) • a - b ∧ (0 < -y ∧ -y < x) ∧
    (∀ t : ℝ, classOf 2 Surface p - (2*Real.pi*t) • firstChernClass p hp =
      (x-6*Real.pi*t) • a + (y+2*Real.pi*t) • b) ∧
    (∀ t : ℝ, classOf 2 Surface p - (2*Real.pi*t) • firstChernClass p hp ∈
      kahlerCone 2 Surface ↔ t < T) ∧
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧
    ∃ w, IsForwardMaximal p w (ENNReal.ofReal T) ∧
      (∀ t ∈ Ico 0 T, classOf 2 Surface (w t) =
        (x-6*Real.pi*t) • a + (y+2*Real.pi*t) • b ∧
        topPowerIntegral hp (w t) = (x-6*Real.pi*t)^2 - (-y-2*Real.pi*t)^2 ∧
        flowVol hp w t = ((x-6*Real.pi*t)^2 - (-y-2*Real.pi*t)^2)/2) ∧
      (x ≤ -3*y → T = (x+y)/(4*Real.pi) ∧
        Tendsto (fun t ↦ topPowerIntegral hp (w t)) (𝓝[<] T) (𝓝 0) ∧
        Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 0)) ∧
      (-3*y < x → T = -y/(2*Real.pi) ∧
        Tendsto (fun t ↦ topPowerIntegral hp (w t)) (𝓝[<] T) (𝓝 ((x+3*y)^2)) ∧
        Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 ((x+3*y)^2/2)) ∧ 0 < (x+3*y)^2/2) := by
  have hc := (cone x y).mp ⟨_,hp,h⟩
  have ht := lifespan hp h
  obtain ⟨w,hw⟩ := forward_solution_at hp ht
  have hT := time_pos hc
  have he (t : ℝ) (ht' : t ∈ Ico 0 (time x y)) :
      classOf 2 Surface (w t) = (x-6*Real.pi*t) • a + (y+2*Real.pi*t) • b ∧
      topPowerIntegral hp (w t) = top x y t ∧ flowVol hp w t = vol x y t := by
    have hx := (hw.2.1.class_eq hp ht'.1 ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht'.2)).trans
      (ray hp h t)
    have hs := square hp hx
    rw [← neg_sq (y+2*Real.pi*t),neg_add'] at hs
    refine ⟨hx,hs,?_⟩
    rw [flowVol,hs,show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]]
    rfl
  have hn : ∀ᶠ t in 𝓝[<] (time x y), t ∈ Ico 0 (time x y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
      with t h₁ h₂
    exact ⟨le_of_lt h₂,h₁⟩
  have htop : top x y =ᶠ[𝓝[<] (time x y)] (fun t ↦ topPowerIntegral hp (w t)) :=
    hn.mono fun t ht' ↦ (he t ht').2.1.symm
  have hvol : vol x y =ᶠ[𝓝[<] (time x y)] flowVol hp w :=
    hn.mono fun t ht' ↦ (he t ht').2.2.symm
  refine ⟨chern hp,hc,ray hp h,ray_mem hp h,hT,ht,w,hw,he,?_,?_⟩
  · intro hl
    exact ⟨time_eq_left hl,(tendsto_top_left hl).congr' htop,(tendsto_vol_left hl).congr' hvol⟩
  intro hr
  refine ⟨time_eq_right hr.le,(tendsto_top_right hr.le).congr' htop,
    (tendsto_vol_right hr.le).congr' hvol,?_⟩
  rw [← vol_at_right hr.le]
  exact vol_at_pos hr

theorem blowup_lifespan (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) :
    ∃ x y : ℝ, classOf 2 Surface p = x • a + y • b ∧ 0 < -y ∧ -y < x ∧
      flowTime p = ENNReal.ofReal (min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))) := by
  obtain ⟨⟨x,y⟩,h,_⟩ := coordinates (classOf 2 Surface p)
  obtain ⟨h₁,h₂⟩ := (cone x y).mp ⟨_,hp,h⟩
  exact ⟨x,y,h,h₁,h₂,lifespan hp h⟩

end KAWA.Ruled
