module

public import RuledForms
public import RuledJac
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Ricci curvature of an explicit volume on the blowup -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


private theorem density_change (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    (baseD z * ambientD j z ^ 2)⁻¹ =
    Complex.normSq (chartJac (chart i j) (chart k l) z) *
      (baseD ((chart k l).val ((chart i j).val.symm z)) *
        ambientD l ((chart k l).val ((chart i j).val.symm z)) ^ 2)⁻¹ := by
  obtain ⟨ha,hb⟩ := weights i j k l z h
  rw [jac i j k l z h,ha,hb,Complex.normSq_eq_norm_sq]
  have h₁ : ‖(if i = k then 1 else -1 : ℂ)‖ = 1 := by split <;> simp
  have h₂ : ‖(if j = l then 1 else -1 : ℂ)‖ = 1 := by split <;> simp
  simp only [norm_div,norm_mul,norm_pow,h₁,h₂,one_mul,one_div,Complex.normSq_eq_norm_sq,
    mul_inv_rev,mul_pow,inv_pow]
  ring

@[expose] def reference : PositiveVolume 2 Surface where
  density e z := (baseD z * ambientD (fiberIndex e) z ^ 2)⁻¹
  off e z hz := (hz (by rw [target_eq]; trivial)).elim
  positive e z _ := inv_pos.mpr (mul_pos (baseD_pos z) (pow_pos (ambientD_pos _ z) _))
  smooth e z _ := ((baseD_smooth z).mul ((ambientD_smooth (fiberIndex e) z).pow 2)).inv
    (mul_pos (baseD_pos z) (pow_pos (ambientD_pos _ z) _)).ne'
  change := by
    intro e f z _ hx
    obtain ⟨i,j,rfl⟩ := chart_cases e
    obtain ⟨k,l,rfl⟩ := chart_cases f
    simp only [fiberIndex_chart]
    exact density_change i j k l z hx

theorem ricci_reference : ricciVolume reference = baseForm + (2 : ℝ) • ambientForm := by
  apply closedForm_ext
  intro e z hz
  let g := Real.log ∘ ambientD (fiberIndex e)
  have he : Real.log ∘ reference.density e =
      -((Real.log ∘ baseD) + (2 : ℝ) • g) := by
    funext y
    simp only [reference,Function.comp_apply,g,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Real.log_inv,Real.log_mul (baseD_pos y).ne'
        (pow_pos (ambientD_pos _ y) _).ne',Real.log_pow,Nat.cast_ofNat]
  rw [ricciVolume_apply _ e hz,he]
  change -localDDC (-((Real.log ∘ baseD) + (2 : ℝ) • g)) z =
    baseForm.val e z + (2 : ℝ) • ambientForm.val e z
  have h : ContDiffAt ℝ 2 g z := (log_ambientD_smooth _ z).of_le (by simp)
  rw [baseForm_apply,ambientForm_apply,localDDC,← neg_one_smul ℝ
    ((Real.log ∘ baseD) + (2 : ℝ) • g),extDeriv_dC_smul,neg_one_smul,neg_neg,
    extDeriv_dC_add ((log_baseD_smooth z).of_le (by simp)) (show ContDiffAt ℝ 2 ((2 : ℝ) • g) z from contDiffAt_const.smul h),
    extDeriv_dC_smul]

/-- The class corresponding to the pullback of a line. -/
@[expose] def a : H11 2 Surface :=
  (2 * Real.pi)⁻¹ • classOf 2 Surface ambientForm

/-- The divisor class from the difference of the plane and ruling pullbacks. -/
@[expose] def b : H11 2 Surface :=
  a - (2 * Real.pi)⁻¹ • classOf 2 Surface baseForm

theorem chern {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) :
    firstChernClass w hw = (3 : ℝ) • a - b := by
  have h := congrArg (fun c : H11 2 Surface ↦ (2 * Real.pi)⁻¹ • c)
    (ricciVolume_class hw reference)
  rw [inv_smul_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero),ricci_reference,
    map_add,map_smul] at h
  rw [← h,b,a]
  module

end KAWA.Ruled
