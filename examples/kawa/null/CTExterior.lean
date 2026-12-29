module

public import CTNefMix
public import CTGerms
import Mathlib.Tactic.Positivity

/-! # Pasting a local upper envelope to a global exterior potential -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ} {a : H11 n X}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped MatrixOrder ComplexOrder
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {u v : X → WithBot ℝ} {c d ν : ℝ} {x : X}


omit [T2Space X] [CompactSpace X] in
theorem UpperLeviAt.constant (h : UpperLeviAt b p c u x) (C : ℝ) :
    UpperLeviAt b p c (fun y ↦ u y + ↑C) x := by
  intro f he hl
  change u x + ↑C = ↑(f x) at he
  let g : FunR := ContMDiffMap.const (-C)
  have hg : ddC n X g = 0 := ddC_zero_of_locally_constant _ (fun _ ↦ .of_forall fun _ ↦ rfl)
  have he' : u x = ↑((f+g) x) := by
    change u x = ↑(f x + -C)
    rw [WithBot.coe_add,← he,add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]
  have hl' : ∀ᶠ y in 𝓝 x, u y ≤ ↑((f+g) y) := by
    filter_upwards [hl] with y hy
    change u y ≤ ↑(f y + -C)
    rw [WithBot.coe_add]
    simpa only [add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero] using
      add_le_add_left hy (↑(-C) : WithBot ℝ)
  have hh := h _ he' hl'
  rwa [map_add,hg,add_zero] at hh

theorem UpperLeviAt.weaken (h : UpperLeviAt b p c u x) (hb : IsKahler b) (hd : d ≤ c) :
    UpperLeviAt b p d u x := by
  intro f he hl e z hz hx
  exact (smul_le_smul_of_nonneg_right hd
    (metricMatrix_posDef hb e hz).posSemidef.nonneg).trans (h f he hl e z hz hx)

omit [T2Space X] [CompactSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
theorem continuous_scaled (hv : Continuous v) (hν : 0 < ν) {ρ : X → ℝ} (hr : Continuous ρ) :
    Continuous (fun y ↦ scaledBranch ν (ρ y) (v y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply continuousAt_add_finite _ (continuous_const.mul hr).continuousAt
  by_cases hy : v y = ⊥
  · apply tendsto_order.mpr
    simp only [hy,WithBot.map_bot,not_lt_bot,false_implies,forall_const,true_and]
    intro a ha
    obtain ⟨r,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha)
    have hl : v y < ↑(ν⁻¹*r) := by rw [hy]; exact WithBot.bot_lt_coe _
    filter_upwards [hv.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    rcases eq_or_ne (v z) ⊥ with h|h
    · rwa [h,WithBot.map_bot]
    obtain ⟨t,ht⟩ := WithBot.ne_bot_iff_exists.mp h
    rw [← ht,WithBot.coe_lt_coe,lt_inv_mul_iff₀ hν] at hz
    rwa [← ht,WithBot.map_coe,WithBot.coe_lt_coe]
  have ht : ContinuousAt (fun z ↦ (v z).unbotD 0) y :=
    (WithBot.tendsto_unbotD 0 hy).comp hv.continuousAt
  apply (WithBot.continuous_coe.continuousAt.comp
    ((show ContinuousAt (fun _ : X ↦ ν) y from continuousAt_const).mul ht)).congr
  filter_upwards [hv.continuousAt.eventually_ne hy] with z hz
  obtain ⟨r,hr'⟩ := WithBot.ne_bot_iff_exists.mp hz
  simp only [Function.comp_apply,Pi.mul_apply,← hr',WithBot.unbotD_coe,WithBot.map_coe]

/-- The maximum is used only on W. At a frontier point the glued function
agrees with the exterior branch on an entire neighbourhood. -/
theorem paste_upper (hb : IsKahler b) {W : Set X} (ho : IsOpen W)
    (huc : ContinuousOn u W) (hvc : Continuous v)
    (hu : ∀ y ∈ W, UpperLeviAt b p c u y) (hv : ∀ y, UpperLeviAt b p d v y)
    (hbd : ∀ y ∈ frontier W, ∀ᶠ z in 𝓝 y, max (u z) (v z) = v z) :
    ∃ ψ : X → WithBot ℝ, Continuous ψ ∧ (∀ y, UpperLeviAt b p (min c d) ψ y) ∧
      (∀ y ∈ W, ψ y = max (u y) (v y)) ∧
      (∀ y ∉ W, ψ =ᶠ[𝓝 y] v) ∧
      ∀ y ∈ W, v y = ⊥ → u y ≠ ⊥ → ψ =ᶠ[𝓝 y] u := by
  classical
  let ψ := W.piecewise (fun y ↦ max (u y) (v y)) v
  have hi (y : X) (hy : y ∈ W) : ψ =ᶠ[𝓝 y] fun z ↦ max (u z) (v z) :=
    (ho.eventually_mem hy).mono fun _ h ↦ piecewise_eq_of_mem _ _ _ h
  have he (y : X) (hy : y ∉ W) : ψ =ᶠ[𝓝 y] v := by
    by_cases h : y ∈ closure W
    · filter_upwards [hbd y (by rw [ho.frontier_eq];exact ⟨h,hy⟩)] with z hz
      by_cases hh : z ∈ W
      · exact (piecewise_eq_of_mem _ _ _ hh).trans hz
      exact piecewise_eq_of_notMem _ _ _ hh
    exact (isClosed_closure.isOpen_compl.eventually_mem h).mono
      fun _ hz ↦ piecewise_eq_of_notMem _ _ _ (fun ha ↦ hz (subset_closure ha))
  refine ⟨ψ,continuous_iff_continuousAt.mpr ?_,?_,fun y hy ↦ (hi y hy).eq_of_nhds,he,?_⟩
  · intro y
    by_cases hy : y ∈ W
    · exact ((huc.continuousAt (ho.mem_nhds hy)).sup hvc.continuousAt).congr (hi y hy).symm
    exact hvc.continuousAt.congr (he y hy).symm
  · intro y
    by_cases hy : y ∈ W
    · have hh := hi y hy
      rcases le_total (u y) (v y) with h|h
      · apply ((hv y).weaken hb (min_le_right _ _)).envelope
        · rw [hh.eq_of_nhds,max_eq_right h]
        filter_upwards [hh] with z hz using hz.symm ▸ le_max_right _ _
      · apply ((hu y hy).weaken hb (min_le_left _ _)).envelope
        · rw [hh.eq_of_nhds,max_eq_left h]
        filter_upwards [hh] with z hz using hz.symm ▸ le_max_left _ _
    exact ((hv y).weaken hb (min_le_right _ _)).envelope
      (he y hy).eq_of_nhds.symm ((he y hy).mono fun _ hz ↦ hz.ge)
  · intro y hy hvy huy
    have hlt : v y < u y := by rw [hvy]; exact bot_lt_iff_ne_bot.mpr huy
    filter_upwards [hi y hy,hvc.continuousAt.eventually_lt
      (huc.continuousAt (ho.mem_nhds hy)) hlt] with z hz h
    exact hz.trans (max_eq_left h.le)

end KAWA.CT
