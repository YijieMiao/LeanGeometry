module

public import RuledBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # KAWA Example 3.16, the intersection test, limiting classes and the volume dichotomy -/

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

theorem duality {w : ↥(closedForms 2 Surface)} (hw : IsKahler w)
    (p : ↥(closedForms 2 Surface)) :
    intersection hw p (representative 1 0) = period true p ∧
    intersection hw p (representative 0 1) = period false p := by
  rw [intersection_eq hw (class_periods p) (representative_class 1 0),
    intersection_eq hw (class_periods p) (representative_class 0 1)]
  simp

/-- The three tests use the signed integral on the surface and the two actual curve integrals. -/
theorem criterion {w : ↥(closedForms 2 Surface)} (hw : IsKahler w)
    (p : ↥(closedForms 2 Surface)) :
    (classOf 2 Surface p ∈ kahlerCone 2 Surface ↔
      0 < topPowerIntegral hw p ∧ 0 < period false p ∧ 0 < period true p) ∧
    (classOf 2 Surface p ∈ kahlerCone 2 Surface ↔
      0 < topPowerIntegral hw p ∧ 0 < intersection hw p (representative 1 0) ∧
        0 < intersection hw p (representative 0 1)) := by
  rw [class_periods p,cone,square hw (class_periods p),(duality hw p).1,(duality hw p).2,
    ← Blowup.cone_iff,neg_neg]
  exact ⟨and_congr_right' and_comm,Iff.rfl⟩

theorem initial_volume {p : ↥(closedForms 2 Surface)} (hp : IsKahler p)
    {x y : ℝ} (h : classOf 2 Surface p = x • a + y • b) :
    kahlerMetricVolume hp = (x^2-y^2)/2 := by
  have he := square hp h
  rw [topPowerIntegral_eq_volume hp hp] at he
  change ((Nat.factorial 2 : ℕ) : ℝ) * kahlerMetricVolume hp = _ at he
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at he
  linarith

theorem terminal_class {p : ↥(closedForms 2 Surface)} (hp : IsKahler p)
    {x y : ℝ} (h : classOf 2 Surface p = x • a + y • b) :
    let T := time x y
    (x ≤ -3*y →
      classOf 2 Surface p - (2 * Real.pi * T) • firstChernClass p hp =
        ((-x-3*y)/2) • (a - b)) ∧
    (-3*y ≤ x →
      classOf 2 Surface p - (2 * Real.pi * T) • firstChernClass p hp =
        (x+3*y) • a) := by
  dsimp only
  rw [ray hp h]
  constructor
  · intro hl
    rw [time_eq_left hl]
    have e : x - 6 * Real.pi * ((x + y) / (4 * Real.pi)) = (-x-3*y)/2 := by
      field_simp
      ring
    have f : y + 2 * Real.pi * ((x + y) / (4 * Real.pi)) = -((-x-3*y)/2) := by
      field_simp
      ring
    rw [e,f,neg_smul,smul_sub,← sub_eq_add_neg]
  intro hr
  rw [(endpoint_right hr).1,(endpoint_right hr).2,zero_smul,add_zero]

end KAWA.Ruled
