module

public import SectionDivisor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The logarithmic pole and its exact Levi form off the exceptional curve -/

public section
noncomputable section
namespace KAWA.Ruled

open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


@[expose] def poleWeight (s : ℝ) (x : Surface) : ℝ := divisorRatio x ^ s

theorem poleWeight_continuous {s : ℝ} (hs : 0 < s) : Continuous (poleWeight s) :=
  divisorRatio_continuous.rpow_const fun _ ↦ Or.inr hs.le

theorem poleWeight_bounds {s : ℝ} (hs : 0 < s) (x : Surface) :
    0 ≤ poleWeight s x ∧ poleWeight s x ≤ 1 := by
  obtain ⟨hn,h1⟩ := divisorRatio_bounds x
  exact ⟨Real.rpow_nonneg hn _,Real.rpow_le_one hn h1 hs.le⟩

theorem poleWeight_pos_iff {s : ℝ} (hs : 0 < s) (x : Surface) :
    0 < poleWeight s x ↔ x ∉ range exceptional := by
  rw [← divisorRatio_zero_iff]
  constructor
  · intro h he
    rw [poleWeight,he,Real.zero_rpow hs.ne'] at h
    exact h.false
  · exact fun h ↦ Real.rpow_pos_of_pos ((divisorRatio_bounds x).1.lt_of_ne (Ne.symm h)) _

private theorem pole_chart {s : ℝ} (hs : 0 < s) (e : Chart 2 Surface) (z : V)
    (hz : 0 < poleWeight s (e.val.symm z)) :
    ContDiffAt ℝ ∞ ((Real.log ∘ poleWeight s) ∘ e.val.symm) z ∧
    localDDC ((Real.log ∘ poleWeight s) ∘ e.val.symm) z =
      s • (baseForm.val e z - ambientForm.val e z) := by
  obtain ⟨i,j,rfl⟩ := chart_cases e
  let g : V → ℂ := fun y ↦ point false j y 0
  have hg : ContDiffAt ℂ ω g z := (point_smooth false j 0).contDiffAt
  have hn : g z ≠ 0 := by
    have h := not_iff_not.mpr (divisorRatio_zero_iff _) |>.mpr ((poleWeight_pos_iff hs _).mp hz)
    rw [divisorRatio_chart] at h
    intro he
    change point false j z 0 = 0 at he
    simp [he] at h
  let f := fun y ↦ Real.log (Complex.normSq (g y))
  let G := Real.log ∘ ambientD j
  let H := Real.log ∘ baseD
  have hf : ContDiffAt ℝ ∞ f z := by
    simp only [f,Complex.normSq_eq_norm_sq]
    exact (((hg.of_le (m := ∞) (by simp)).restrict_scalars ℝ).norm_sq ℝ).log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  have hH : ContDiffAt ℝ ∞ H z := log_baseD_smooth z
  have hG : ContDiffAt ℝ ∞ ((-1 : ℝ) • G) z :=
    contDiffAt_const.smul (log_ambientD_smooth j z)
  have he : (Real.log ∘ poleWeight s) ∘ (chart i j).val.symm =ᶠ[𝓝 z]
      s • ((f + H) + (-1 : ℝ) • G) := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with y hy
    have hp : 0 < ‖g y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) _
    simp only [Function.comp_apply,poleWeight,divisorRatio_chart,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,H,G,f,Complex.normSq_eq_norm_sq]
    change Real.log ((‖g y‖ ^ 2 * baseD y / ambientD j y) ^ s) = _
    rw [Real.log_rpow (div_pos (mul_pos hp (baseD_pos y)) (ambientD_pos j y)),
      Real.log_div (mul_pos hp (baseD_pos y)).ne' (ambientD_pos j y).ne',
      Real.log_mul hp.ne' (baseD_pos y).ne',neg_one_mul,sub_eq_add_neg]
  have hd : ContDiffAt ℝ ∞ (s • ((f + H) + (-1 : ℝ) • G)) z :=
    contDiffAt_const.smul ((hf.add hH).add hG)
  refine ⟨hd.congr_of_eventuallyEq he,?_⟩
  rw [localDDC_congr he,baseForm_apply,ambientForm_apply,fiberIndex_chart,
    localDDC,extDeriv_dC_smul,
    extDeriv_dC_add (show ContDiffAt ℝ 2 (f + H) z from (hf.add hH).of_le (by simp)) (hG.of_le (by simp)),
    extDeriv_dC_add (hf.of_le (by simp)) (hH.of_le (by simp)),
    extDeriv_dC_smul,neg_one_smul]
  unfold f
  rw [extDeriv_dC_log_normSq_zero hg hn,zero_add,← sub_eq_add_neg]

theorem poleWeight_regular {s : ℝ} (hs : 0 < s) (x : Surface) (hx : 0 < poleWeight s x) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (Real.log ∘ poleWeight s) x := by
  let : IsManifold 𝓘(ℝ,V) ∞ Surface := real_smooth_manifold
  let e := achart V x
  have h : x ∈ e.val.source := mem_chart_source _ _
  have he := subset_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) e.property
  have hp := (pole_chart hs e (e.val x) (by rwa [e.val.left_inv h])).1
  have hf := contMDiffAt_iff_contDiffAt.mpr hp
  apply (hf.comp x (contMDiffAt_of_mem_maximalAtlas he h)).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.eventually_mem h] with y hy
  simp only [Function.comp_apply,e.val.left_inv hy]

theorem poleWeight_levi {s : ℝ} (hs : 0 < s) (e : Chart 2 Surface) (z : V)
    (hz : 0 < poleWeight s (e.val.symm z)) :
    leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ poleWeight s) ∘ e.val.symm)) z) =
      metricMatrix (s • (baseForm - ambientForm)) e z := by
  obtain ⟨hf,he⟩ := pole_chart hs e z hz
  symm
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  change (s • (baseForm.val e z - ambientForm.val e z)) ![u,v] = _
  rw [← he,localDDC,extDeriv_dC_eq (hf.of_le (by simp)),dotProduct_leviMatrix]

end KAWA.Ruled
