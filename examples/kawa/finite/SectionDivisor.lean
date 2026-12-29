module

public import SectionBlowup
public import RuledSectionImage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A global defining weight for the exceptional divisor

Use the ratio of the first two squared homogeneous coordinates to the
total squared norm. The complement is the hyperplane weight used for
the support calculation in Example 3.16.
-/

public section
noncomputable section
namespace KAWA.Ruled

open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private def ratioZ (j : Bool) (z : V) : ℝ :=
  ‖point false j z 2‖ ^ 2 / ambientD j z

private theorem ratioZ_smooth (j : Bool) (z : V) : ContDiffAt ℝ ∞ (ratioZ j) z := by
  have hp : ContDiffAt ℝ ∞ (fun z ↦ point false j z 2) z :=
    ((point_smooth false j 2).of_le (m := ∞) (by simp)).contDiffAt.restrict_scalars ℝ
  exact (hp.norm_sq ℝ).div (ambientD_smooth j z) (ambientD_pos j z).ne'

private theorem ratioZ_change (e f : Chart 2 Surface) (z : V)
    (h : e.val.symm z ∈ f.val.source) :
    ratioZ (fiberIndex e) z = ratioZ (fiberIndex f) (f.val (e.val.symm z)) := by
  obtain ⟨i,j,rfl⟩ := chart_cases e
  obtain ⟨k,l,rfl⟩ := chart_cases f
  let y := (chart k l).val ((chart i j).val.symm z)
  have hn : point i j z (slot k l) ≠ 0 := ((overlap i j k l z).mp h).2
  have hp : point false l y 2 = point false j z 2 / point i j z (slot k l) := by
    unfold y
    rw [transition]
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [point,slot] at hn ⊢ <;> field_simp
  rw [fiberIndex_chart,fiberIndex_chart,ratioZ,ratioZ,(weights i j k l z h).2,
    Complex.normSq_eq_norm_sq]
  change _ = ‖point false l y 2‖ ^ 2 / ambientD l y
  rw [hp,norm_div,div_pow,div_div]

private def rho (x : Surface) : ℝ :=
  ratioZ (fiberIndex (achart V x)) (chartAt V x x)

private theorem rho_chart (e : Chart 2 Surface) (z : V) :
    rho (e.val.symm z) = ratioZ (fiberIndex e) z :=
  (ratioZ_change e (achart V (e.val.symm z)) z (mem_chart_source _ _)).symm

private theorem rho_continuous : Continuous rho := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  refine ((ratioZ_smooth (fiberIndex e) (e.val x)).continuousAt.comp
    (e.val.continuousAt he)).congr ?_
  filter_upwards [e.val.open_source.eventually_mem he] with y hy
  simp only [Function.comp_apply,← rho_chart,e.val.left_inv hy]


def divisorRatio (x : Surface) : ℝ := 1 - rho x

theorem divisorRatio_continuous : Continuous divisorRatio :=
  continuous_const.sub rho_continuous

theorem divisorRatio_chart (i j : Bool) (z : V) :
    divisorRatio ((chart i j).val.symm z) =
      ‖point false j z 0‖ ^ 2 * baseD z / ambientD j z := by
  rw [divisorRatio,rho_chart,fiberIndex_chart,ratioZ,sub_eq_iff_eq_add]
  rw [← add_div,eq_div_iff (ambientD_pos _ _).ne']
  cases j <;> simp [point,ambientD]
  ring

theorem divisorRatio_bounds (x : Surface) : 0 ≤ divisorRatio x ∧ divisorRatio x ≤ 1 := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  obtain ⟨i,j,he⟩ := chart_cases e
  rw [← e.val.left_inv hx,he]
  constructor
  · rw [divisorRatio_chart]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (baseD_pos _).le) (ambientD_pos _ _).le
  · rw [divisorRatio,rho_chart,ratioZ]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (ambientD_pos _ _).le)

theorem divisorRatio_zero_iff (x : Surface) :
    divisorRatio x = 0 ↔ x ∈ range exceptional := by
  rw [range_exceptional,mem_preimage,mem_singleton_iff]
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  obtain ⟨i,j,he⟩ := chart_cases e
  rw [← e.val.left_inv hx,he,divisorRatio_chart]
  cases j
  · rw [exceptional_iff]
    simp [point,div_eq_zero_iff,(baseD_pos _).ne',(ambientD_pos _ _).ne']
  · have hne : blowdown ((chart i true).val.symm ((chart i true).val x)) ≠ center := by
      intro h
      rw [he] at hx
      rw [(chart i true).val.left_inv hx] at h
      have hslot : (blowdown x).rep (slot i true) ≠ 0 := hx.2
      rw [h] at hslot
      have hh := (center_iff _).mp (rfl : center = center)
      cases i
      · exact hslot hh.1
      · exact hslot hh.2
    simp [hne,point,div_eq_zero_iff,(baseD_pos _).ne',(ambientD_pos _ _).ne']

end KAWA.Ruled
