module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # KAWA Example 3.16, the intersection plane

This module gives the numerical deductions on pp. 25–26 after choosing coordinates
with intersection matrix diag(1, -1) and first Chern class (3, -1). Geometric
identification of the intersection plane is a separate step.
-/

public section
noncomputable section
namespace KAWA.Blowup

open Set Filter
open scoped Topology ENNReal

/-- Intersection pairing in the ordered basis of hyperplane and exceptional classes. -/
@[expose] def pairing (u v : ℝ × ℝ) : ℝ := u.1 * v.1 - u.2 * v.2

theorem pairing_basis :
    pairing (1, 0) (1, 0) = 1 ∧ pairing (0, 1) (0, 1) = -1 ∧
      pairing (1, 0) (0, 1) = 0 := by
  norm_num [pairing]

theorem pairing_self (x y : ℝ) : pairing (x, y) (x, y) = x ^ 2 - y ^ 2 := by
  simp only [pairing, sq]

theorem pairing_tests (x y : ℝ) :
    (0 < pairing (x, y) (x, y) ∧ 0 < pairing (x, y) (1, 0) ∧
      0 < pairing (x, y) (0, 1)) ↔ 0 < x ^ 2 - y ^ 2 ∧ 0 < x ∧ 0 < -y := by
  rw [pairing_self]
  simp [pairing]

/-- Equivalence (3.35)–(3.36), including the strict boundary conditions. -/
theorem cone_iff (x y : ℝ) :
    (0 < x ^ 2 - y ^ 2 ∧ 0 < x ∧ 0 < -y) ↔ 0 < -y ∧ -y < x := by
  rw [← neg_sq y, sub_pos]
  constructor
  · rintro ⟨h,hx,hy⟩
    exact ⟨hy,(sq_lt_sq₀ hy.le hx.le).mp h⟩
  · rintro ⟨hy,h⟩
    have hx := hy.trans h
    exact ⟨(sq_lt_sq₀ hy.le hx.le).mpr h,hx,hy⟩

theorem pairing_criterion (x y : ℝ) :
    (0 < pairing (x, y) (x, y) ∧ 0 < pairing (x, y) (1, 0) ∧
      0 < pairing (x, y) (0, 1)) ↔ 0 < -y ∧ -y < x :=
  (pairing_tests x y).trans (cone_iff x y)

theorem class_ray (x y t : ℝ) :
    (x, y) - (2 * Real.pi * t) • ((3, -1) : ℝ × ℝ) =
      (x - 6 * Real.pi * t, y + 2 * Real.pi * t) := by
  ext <;> simp [smul_eq_mul]
  ring

/-- The first intersection of the ray with the boundary of the open cone. -/
@[expose] def time (x y : ℝ) : ℝ :=
  min ((x + y) / (4 * Real.pi)) (-y / (2 * Real.pi))

variable {x y : ℝ}

theorem cone_at_iff_all (x y t : ℝ) :
    (0 < -(y + 2 * Real.pi * t) ∧ -(y + 2 * Real.pi * t) < x - 6 * Real.pi * t) ↔
      t < time x y := by
  rw [time,lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem cone_at_iff (_hx : 0 < -y ∧ -y < x) (t : ℝ) :
    (0 < -(y + 2 * Real.pi * t) ∧ -(y + 2 * Real.pi * t) < x - 6 * Real.pi * t) ↔
      t < time x y :=
  cone_at_iff_all x y t

theorem time_pos (hx : 0 < -y ∧ -y < x) : 0 < time x y := by
  rw [← cone_at_iff_all]
  simpa using hx

theorem class_time (hx : 0 < -y ∧ -y < x) :
    sSup {t : ℝ | 0 < t ∧ 0 < -(y + 2 * Real.pi * t) ∧
      -(y + 2 * Real.pi * t) < x - 6 * Real.pi * t} = time x y := by
  simp_rw [cone_at_iff hx]
  exact csSup_Ioo (time_pos hx)

theorem cone_at_iff_ofReal (hx : 0 < -y ∧ -y < x) (t : ℝ) :
    (0 < -(y + 2 * Real.pi * t) ∧ -(y + 2 * Real.pi * t) < x - 6 * Real.pi * t) ↔
      ENNReal.ofReal t < ENNReal.ofReal (time x y) := by
  rw [cone_at_iff hx, ENNReal.ofReal_lt_ofReal_iff (time_pos hx)]

theorem time_eq_left (hle : x ≤ -3 * y) : time x y = (x + y) / (4 * Real.pi) := by
  apply min_eq_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hle Real.pi_pos.le]

theorem time_eq_right (hle : -3 * y ≤ x) : time x y = -y / (2 * Real.pi) := by
  apply min_eq_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hle Real.pi_pos.le]

theorem endpoint_left (hle : x ≤ -3 * y) :
    x - 6 * Real.pi * time x y = (-x - 3 * y) / 2 ∧
      y + 2 * Real.pi * time x y = (x + 3 * y) / 2 := by
  rw [time_eq_left hle]
  constructor <;> field_simp <;> ring

theorem endpoint_right (hle : -3 * y ≤ x) :
    x - 6 * Real.pi * time x y = x + 3 * y ∧ y + 2 * Real.pi * time x y = 0 := by
  rw [time_eq_right hle]
  constructor <;> field_simp <;> ring

/-- Unnormalised self-intersection, the polynomial printed on page 26. -/
@[expose] def top (x y t : ℝ) : ℝ :=
  (x - 6 * Real.pi * t) ^ 2 - (-y - 2 * Real.pi * t) ^ 2

/-- Riemannian volume in complex dimension two, using the convention on page 9. -/
@[expose] def vol (x y t : ℝ) : ℝ := top x y t / 2

theorem top_eq_pairing (x y t : ℝ) :
    top x y t = pairing ((x, y) - (2 * Real.pi * t) • ((3, -1) : ℝ × ℝ))
      ((x, y) - (2 * Real.pi * t) • ((3, -1) : ℝ × ℝ)) := by
  rw [class_ray,pairing_self,top,← neg_add',neg_sq]

theorem vol_eq (x y t : ℝ) :
    vol x y t = ((x - 6 * Real.pi * t) ^ 2 - (-y - 2 * Real.pi * t) ^ 2) / 2 :=
  rfl

theorem top_pos {t : ℝ} (ht : t < time x y) : 0 < top x y t := by
  rw [top_eq_pairing,class_ray,pairing_self]
  exact ((cone_iff _ _).mpr ((cone_at_iff_all _ _ _).mpr ht)).1

theorem vol_pos {t : ℝ} (ht : t < time x y) : 0 < vol x y t :=
  half_pos (top_pos ht)

theorem top_at_left (hle : x ≤ -3 * y) : top x y (time x y) = 0 := by
  rw [top_eq_pairing,class_ray,pairing_self,(endpoint_left hle).1,(endpoint_left hle).2]
  ring

theorem top_at_right (hle : -3 * y ≤ x) : top x y (time x y) = (x + 3 * y) ^ 2 := by
  rw [top_eq_pairing,class_ray,pairing_self,(endpoint_right hle).1,(endpoint_right hle).2]
  ring

theorem vol_at_left (hle : x ≤ -3 * y) : vol x y (time x y) = 0 := by
  rw [vol,top_at_left hle,zero_div]

theorem vol_at_right (hle : -3 * y ≤ x) : vol x y (time x y) = (x + 3 * y) ^ 2 / 2 := by
  rw [vol,top_at_right hle]

theorem top_at_pos (hlt : -3 * y < x) : 0 < top x y (time x y) := by
  rw [top_at_right hlt.le]
  exact pow_pos (by linarith : 0 < x + 3 * y) 2

theorem vol_at_pos (hlt : -3 * y < x) : 0 < vol x y (time x y) :=
  half_pos (top_at_pos hlt)

theorem vol_at_zero_iff (x y : ℝ) : vol x y (time x y) = 0 ↔ x ≤ -3 * y := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, vol_at_left⟩
  exact (vol_at_pos hlt).ne' h

theorem tendsto_top (x y : ℝ) : Tendsto (top x y) (𝓝[<] (time x y)) (𝓝 (top x y (time x y))) := by
  have h : Continuous (top x y) := by unfold top; fun_prop
  exact h.continuousAt.continuousWithinAt

theorem tendsto_vol (x y : ℝ) : Tendsto (vol x y) (𝓝[<] (time x y)) (𝓝 (vol x y (time x y))) :=
  (tendsto_top x y).div_const 2

theorem tendsto_top_left (hle : x ≤ -3 * y) :
    Tendsto (top x y) (𝓝[<] (time x y)) (𝓝 0) :=
  top_at_left hle ▸ tendsto_top x y

theorem tendsto_top_right (hle : -3 * y ≤ x) :
    Tendsto (top x y) (𝓝[<] (time x y)) (𝓝 ((x + 3 * y) ^ 2)) :=
  top_at_right hle ▸ tendsto_top x y

theorem tendsto_vol_left (hle : x ≤ -3 * y) :
    Tendsto (vol x y) (𝓝[<] (time x y)) (𝓝 0) :=
  vol_at_left hle ▸ tendsto_vol x y

theorem tendsto_vol_right (hle : -3 * y ≤ x) :
    Tendsto (vol x y) (𝓝[<] (time x y)) (𝓝 ((x + 3 * y) ^ 2 / 2)) :=
  vol_at_right hle ▸ tendsto_vol x y

theorem tendsto_vol_zero_iff (x y : ℝ) :
    Tendsto (vol x y) (𝓝[<] (time x y)) (𝓝 0) ↔ x ≤ -3 * y :=
  ⟨fun h ↦ (vol_at_zero_iff x y).mp (tendsto_nhds_unique (tendsto_vol x y) h),
    tendsto_vol_left⟩

/-- In the strict cone, replacing Riemannian volume by the top integral changes its value. -/
theorem vol_ne_top {t : ℝ} (ht : t < time x y) : vol x y t ≠ top x y t :=
  (half_lt_self (top_pos ht)).ne

/-- Numerical witness for the two conventions, initially and in the noncollapsed limit. -/
theorem normalization_witness :
    (0 < -(-1 : ℝ) ∧ -(-1 : ℝ) < 4) ∧ time 4 (-1) = 1 / (2 * Real.pi) ∧
      top 4 (-1) 0 = 15 ∧ vol 4 (-1) 0 = 15 / 2 ∧
      top 4 (-1) (time 4 (-1)) = 1 ∧ vol 4 (-1) (time 4 (-1)) = 1 / 2 := by
  have h : -3 * (-1 : ℝ) ≤ 4 := by norm_num
  rw [top_at_right h, vol_at_right h, time_eq_right h]
  norm_num [vol,top]

end KAWA.Blowup
