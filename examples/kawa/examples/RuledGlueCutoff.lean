module

public import RuledWeights
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Splitting an overlap function using a homogeneous cutoff in Example 3.16 -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private def height (j : Bool) (z : V) : ℝ :=
  2 - 3 * (‖point false j z 2‖ ^ 2 / ambientD j z)

private theorem height_smooth (j : Bool) (z : V) : ContDiffAt ℝ ∞ (height j) z := by
  have hp : ContDiffAt ℝ ∞ (fun z ↦ point false j z 2) z :=
    ((point_smooth false j 2).of_le (m := ∞) (by simp)).contDiffAt.restrict_scalars ℝ
  exact contDiffAt_const.sub (contDiffAt_const.mul
    ((hp.norm_sq ℝ).div (ambientD_smooth j z) (ambientD_pos j z).ne'))

private theorem height_transition (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    height j z = height l ((chart k l).val ((chart i j).val.symm z)) := by
  let y := (chart k l).val ((chart i j).val.symm z)
  have hn : point i j z (slot k l) ≠ 0 := ((overlap i j k l z).mp h).2
  have hp : point false l y 2 = point false j z 2 / point i j z (slot k l) := by
    unfold y
    rw [transition]
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [point,slot] at hn ⊢ <;> field_simp
  unfold height
  rw [(weights i j k l z h).2, Complex.normSq_eq_norm_sq]
  change _ = 2 - 3 * (‖point false l y 2‖ ^ 2 / ambientD l y)
  rw [hp,norm_div,div_pow,div_div]

/-- Local splitting functions for an overlap primitive. The first function
vanishes near the exceptional curve and the second near the line at infinity. -/
def splitOverlap (F : Surface → ℝ) (i j : Bool) (z : V) : ℝ :=
  (Real.smoothTransition (height j z) - (if j then 1 else 0)) * F (param i j z)

private theorem splitOverlap_zero (F : Surface → ℝ) (i j : Bool) (z : V) (hz : z 1 = 0) :
    splitOverlap F i j =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  have ht := (height_smooth j z).continuousAt
  cases j
  · have hh : height false z < 0 := by
      norm_num [height,point,ambientD,hz]
    filter_upwards [ht.eventually (gt_mem_nhds hh)] with y hy
    simp [splitOverlap,Real.smoothTransition.zero_of_nonpos hy.le]
  · have hh : 1 < height true z := by norm_num [height,point,ambientD,hz]
    filter_upwards [ht.eventually (lt_mem_nhds hh)] with y hy
    simp [splitOverlap,Real.smoothTransition.one_of_one_le hy.le]

private theorem param_change (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    param k l ((chart k l).val ((chart i j).val.symm z)) = param i j z :=
  (chart k l).val.left_inv h

private theorem on_overlap (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    ∀ᶠ y in 𝓝 z, (chart i j).val.symm y ∈ (chart k l).val.source :=
  (continuous_param i j).continuousAt.eventually ((chart k l).val.open_source.eventually_mem h)

theorem splitOverlap_smooth (F : Surface → ℝ)
    (hF : ∀ i (z : V), z 1 ≠ 0 → ContDiffAt ℝ ∞ (F ∘ param i false) z)
    (i j : Bool) (z : V) : ContDiffAt ℝ ∞ (splitOverlap F i j) z := by
  by_cases hz : z 1 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (splitOverlap_zero F i j z hz)
  have hp : ContDiffAt ℝ ∞ (F ∘ param i j) z := by
    cases j
    · exact hF _ _ hz
    have h : (chart i true).val.symm z ∈ (chart i false).val.source := by
      rw [overlap]
      cases i <;> simp [direction,point,slot,baseSlot,hz]
    have hn : ((chart i false).val ((chart i true).val.symm z)) 1 ≠ 0 := by
      rw [transition]
      cases i <;> simp [direction,point,slot,baseSlot,hz]
    have ht := (transition_smooth _ _ _ _ z h).of_le (m := ∞) (by simp)
    refine ((hF i _ hn).comp z (ht.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [on_overlap i true i false z h] with y hy
    simp only [Function.comp_apply,param_change _ _ _ _ _ hy]
  exact ((Real.smoothTransition.contDiffAt.comp z (height_smooth j z)).sub
    contDiffAt_const).mul hp

theorem splitOverlap_eq (F : Surface → ℝ) (i j k : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k j).val.source) :
    splitOverlap F i j =ᶠ[𝓝 z] splitOverlap F k j ∘ ((chart k j).val ∘ (chart i j).val.symm) := by
  filter_upwards [on_overlap i j k j z h] with y hy
  simp only [Function.comp_apply,splitOverlap,param_change _ _ _ _ _ hy,height_transition _ _ _ _ _ hy]

theorem splitOverlap_sub (F : Surface → ℝ) (i : Bool) (z : V)
    (h : (chart i false).val.symm z ∈ (chart i true).val.source) :
    splitOverlap F i false =ᶠ[𝓝 z]
      (splitOverlap F i true ∘ ((chart i true).val ∘ (chart i false).val.symm)) + F ∘ param i false := by
  filter_upwards [on_overlap i false i true z h] with y hy
  simp [Function.comp_apply,splitOverlap,param_change _ _ _ _ _ hy,height_transition _ _ _ _ _ hy]
  ring

end KAWA.Ruled
