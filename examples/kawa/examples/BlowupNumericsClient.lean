module

import BlowupNumerics
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace KAWA.Blowup

open Set Filter
open scoped Topology ENNReal

assert_no_sorry KAWA.Blowup.pairing
#print axioms KAWA.Blowup.pairing
assert_no_sorry KAWA.Blowup.pairing_basis
#print axioms KAWA.Blowup.pairing_basis
assert_no_sorry KAWA.Blowup.pairing_self
#print axioms KAWA.Blowup.pairing_self
assert_no_sorry KAWA.Blowup.pairing_tests
#print axioms KAWA.Blowup.pairing_tests
assert_no_sorry KAWA.Blowup.cone_iff
#print axioms KAWA.Blowup.cone_iff
assert_no_sorry KAWA.Blowup.pairing_criterion
#print axioms KAWA.Blowup.pairing_criterion
assert_no_sorry KAWA.Blowup.class_ray
#print axioms KAWA.Blowup.class_ray
assert_no_sorry KAWA.Blowup.time
#print axioms KAWA.Blowup.time
assert_no_sorry KAWA.Blowup.cone_at_iff_all
#print axioms KAWA.Blowup.cone_at_iff_all
assert_no_sorry KAWA.Blowup.cone_at_iff
#print axioms KAWA.Blowup.cone_at_iff
assert_no_sorry KAWA.Blowup.time_pos
#print axioms KAWA.Blowup.time_pos
assert_no_sorry KAWA.Blowup.class_time
#print axioms KAWA.Blowup.class_time
assert_no_sorry KAWA.Blowup.cone_at_iff_ofReal
#print axioms KAWA.Blowup.cone_at_iff_ofReal
assert_no_sorry KAWA.Blowup.time_eq_left
#print axioms KAWA.Blowup.time_eq_left
assert_no_sorry KAWA.Blowup.time_eq_right
#print axioms KAWA.Blowup.time_eq_right
assert_no_sorry KAWA.Blowup.endpoint_left
#print axioms KAWA.Blowup.endpoint_left
assert_no_sorry KAWA.Blowup.endpoint_right
#print axioms KAWA.Blowup.endpoint_right
assert_no_sorry KAWA.Blowup.top
#print axioms KAWA.Blowup.top
assert_no_sorry KAWA.Blowup.vol
#print axioms KAWA.Blowup.vol
assert_no_sorry KAWA.Blowup.top_eq_pairing
#print axioms KAWA.Blowup.top_eq_pairing
assert_no_sorry KAWA.Blowup.vol_eq
#print axioms KAWA.Blowup.vol_eq
assert_no_sorry KAWA.Blowup.top_pos
#print axioms KAWA.Blowup.top_pos
assert_no_sorry KAWA.Blowup.vol_pos
#print axioms KAWA.Blowup.vol_pos
assert_no_sorry KAWA.Blowup.top_at_left
#print axioms KAWA.Blowup.top_at_left
assert_no_sorry KAWA.Blowup.top_at_right
#print axioms KAWA.Blowup.top_at_right
assert_no_sorry KAWA.Blowup.vol_at_left
#print axioms KAWA.Blowup.vol_at_left
assert_no_sorry KAWA.Blowup.vol_at_right
#print axioms KAWA.Blowup.vol_at_right
assert_no_sorry KAWA.Blowup.top_at_pos
#print axioms KAWA.Blowup.top_at_pos
assert_no_sorry KAWA.Blowup.vol_at_pos
#print axioms KAWA.Blowup.vol_at_pos
assert_no_sorry KAWA.Blowup.vol_at_zero_iff
#print axioms KAWA.Blowup.vol_at_zero_iff
assert_no_sorry KAWA.Blowup.tendsto_top
#print axioms KAWA.Blowup.tendsto_top
assert_no_sorry KAWA.Blowup.tendsto_vol
#print axioms KAWA.Blowup.tendsto_vol
assert_no_sorry KAWA.Blowup.tendsto_top_left
#print axioms KAWA.Blowup.tendsto_top_left
assert_no_sorry KAWA.Blowup.tendsto_top_right
#print axioms KAWA.Blowup.tendsto_top_right
assert_no_sorry KAWA.Blowup.tendsto_vol_left
#print axioms KAWA.Blowup.tendsto_vol_left
assert_no_sorry KAWA.Blowup.tendsto_vol_right
#print axioms KAWA.Blowup.tendsto_vol_right
assert_no_sorry KAWA.Blowup.tendsto_vol_zero_iff
#print axioms KAWA.Blowup.tendsto_vol_zero_iff
assert_no_sorry KAWA.Blowup.vol_ne_top
#print axioms KAWA.Blowup.vol_ne_top
assert_no_sorry KAWA.Blowup.normalization_witness
#print axioms KAWA.Blowup.normalization_witness

example (x y : ℝ) :
    (0 < pairing (x, y) (x, y) ∧ 0 < pairing (x, y) (1, 0) ∧
      0 < pairing (x, y) (0, 1)) ↔ 0 < -y ∧ -y < x :=
  pairing_criterion x y

example (x y : ℝ) (hx : 0 < -y ∧ -y < x) :
    sSup {t : ℝ | 0 < t ∧ 0 < -(y + 2 * Real.pi * t) ∧
      -(y + 2 * Real.pi * t) < x - 6 * Real.pi * t} =
        min ((x + y) / (4 * Real.pi)) (-y / (2 * Real.pi)) :=
  class_time hx

example (x y : ℝ) (hx : 0 < -y ∧ -y < x) (t : ℝ) :
    (0 < -(y + 2 * Real.pi * t) ∧ -(y + 2 * Real.pi * t) < x - 6 * Real.pi * t) ↔
      ENNReal.ofReal t < ENNReal.ofReal (min ((x + y) / (4 * Real.pi)) (-y / (2 * Real.pi))) :=
  cone_at_iff_ofReal hx t

example (x y : ℝ) (hx : 0 < -y ∧ -y < x) (he : x = -3 * y) :
    0 < time x y ∧ ((x, y) - (2 * Real.pi * time x y) • ((3, -1) : ℝ × ℝ)) = (0, 0) := by
  refine ⟨time_pos hx, ?_⟩
  rw [class_ray, (endpoint_right he.ge).1, (endpoint_right he.ge).2,
    show x + 3 * y = 0 by linarith]

example (x y : ℝ) (h : x ≤ -3 * y) :
    time x y = (x + y) / (4 * Real.pi) ∧
      Tendsto (fun t ↦ (x - 6 * Real.pi * t) ^ 2 - (-y - 2 * Real.pi * t) ^ 2)
        (𝓝[<] (time x y)) (𝓝 0) ∧
      Tendsto (vol x y) (𝓝[<] (time x y)) (𝓝 0) :=
  ⟨time_eq_left h, tendsto_top_left h, tendsto_vol_left h⟩

example (x y : ℝ) (h : -3 * y < x) :
    time x y = -y / (2 * Real.pi) ∧
      Tendsto (top x y) (𝓝[<] (time x y)) (𝓝 ((x + 3 * y) ^ 2)) ∧
      Tendsto (fun t ↦ ((x - 6 * Real.pi * t) ^ 2 - (-y - 2 * Real.pi * t) ^ 2) / 2)
        (𝓝[<] (time x y)) (𝓝 ((x + 3 * y) ^ 2 / 2)) ∧ 0 < (x + 3 * y) ^ 2 / 2 := by
  refine ⟨time_eq_right h.le, tendsto_top_right h.le, tendsto_vol_right h.le, ?_⟩
  rw [← vol_at_right h.le]
  exact vol_at_pos h

example (x y : ℝ) (hx : 0 < -y ∧ -y < x) :
    ¬ ∀ t : ℝ, 0 ≤ t → t < time x y →
      vol x y t = (x - 6 * Real.pi * t) ^ 2 - (-y - 2 * Real.pi * t) ^ 2 :=
  fun h ↦ vol_ne_top (time_pos hx) (h 0 le_rfl (time_pos hx))

end KAWA.Blowup
