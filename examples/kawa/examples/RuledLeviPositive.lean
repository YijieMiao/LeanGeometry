module

public import RuledLevi
import LeanGeometry.Geometry.Complex.ChartHessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted Fubini–Study metrics on the incidence charts in Example 3.16 -/

public section
noncomputable section
namespace KAWA.Ruled

open Complex Matrix
open scoped ComplexOrder
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 900000

private theorem sq_pos {a : ℂ} (ha : a ≠ 0) : 0 < star a * a := by
  rw [star_def,conj_mul',← ofReal_pow,Complex.pos_iff,ofReal_re,ofReal_im]
  exact ⟨pow_pos (norm_pos_iff.mpr ha) 2,rfl⟩

theorem posDef_two_of_det {A : Matrix (Fin 2) (Fin 2) ℂ} (hh : A.IsHermitian)
    (h₁ : 0 < A 1 1) (hd : 0 < A.det) : A.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hh,?_⟩
  intro v hv
  apply (mul_pos_iff_of_pos_right h₁).mp
  have h : (star v ⬝ᵥ A *ᵥ v) * A 1 1 =
      A.det * (star (v 0) * v 0) + star ((A *ᵥ v) 1) * (A *ᵥ v) 1 := by
    simp only [dotProduct,mulVec,Fin.sum_univ_two,Pi.star_apply,det_fin_two,star_add,
      star_mul,hh.apply]
    ring
  rw [h]
  by_cases h₀ : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro he
      apply hv
      ext i
      fin_cases i
      · exact h₀
      · exact he
    rw [h₀,mul_zero,mul_zero,zero_add]
    apply sq_pos
    simp [mulVec,dotProduct,Fin.sum_univ_two,h₀,h',h₁.ne']
  exact add_pos_of_pos_of_nonneg (mul_pos hd (sq_pos h₀)) (star_mul_self_nonneg _)

theorem weighted_det (r s : ℝ) (j : Bool) (z : V) :
    (r • ambientM j z + s • baseM z).det =
      ((r ^ 2 * ((if j then 1 else ‖z 1‖ ^ 2) / ambientD j z ^ 3) +
        r * s / (baseD z * ambientD j z ^ 2) : ℝ) : ℂ) := by
  have h : (r • ambientM j z + s • baseM z).det =
      (r : ℂ) ^ 2 * (ambientM j z).det +
      (r : ℂ) * s * (((baseD z)⁻¹ ^ 2 : ℝ) : ℂ) * ambientM j z 1 1 := by
    rw [baseM_eq]
    simp [det_fin_two,real_smul]
    ring
  rw [h,ambientM_det,ambientM_11]
  have hb : (baseD z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (baseD_pos z).ne'
  have hd : (ambientD j z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ambientD_pos j z).ne'
  simp only [ofReal_add,ofReal_mul,ofReal_div,ofReal_pow,ofReal_inv]
  congr 1
  field_simp

theorem weighted_posDef {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (j : Bool) (z : V) :
    (r • ambientM j z + s • baseM z).PosDef := by
  have ha : (ambientM j z).IsHermitian :=
    isHermitian_leviMatrix ((log_ambientD_smooth j z).of_le (by simp))
  have hb : (baseM z).IsHermitian :=
    isHermitian_leviMatrix ((log_baseD_smooth z).of_le (by simp))
  have hd := ambientD_pos j z
  have hp := baseD_pos z
  refine posDef_two_of_det ((ha.smul (IsSelfAdjoint.all r)).add (hb.smul (IsSelfAdjoint.all s))) ?_ ?_
  · have h₀ : baseM z 1 1 = 0 := by simp [baseM_eq]
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,h₀,smul_zero,add_zero,ambientM_11,
      real_smul,← ofReal_mul,Complex.pos_iff,ofReal_re,ofReal_im]
    exact ⟨by positivity,rfl⟩
  · rw [weighted_det,Complex.pos_iff,ofReal_re,ofReal_im]
    exact ⟨by split <;> positivity,rfl⟩

/-- The affine projective-plane chart never meets the exceptional divisor. -/
theorem ambientM_true_posDef (z : V) : (ambientM true z).PosDef := by
  refine posDef_two_of_det
    (isHermitian_leviMatrix ((log_ambientD_smooth true z).of_le (by simp))) ?_ ?_
  · rw [ambientM_11,Complex.pos_iff,ofReal_re,ofReal_im]
    exact ⟨div_pos (baseD_pos z) (pow_pos (ambientD_pos true z) 2),rfl⟩
  · rw [ambientM_det,Complex.pos_iff,ofReal_re,ofReal_im]
    exact ⟨div_pos zero_lt_one (pow_pos (ambientD_pos true z) 3),rfl⟩

end KAWA.Ruled
