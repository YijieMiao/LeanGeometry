module

public import RuledClass
public import RuledVolume
public import RuledRestriction
public import SphereFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # The two sections and intersection numbers on the one-point blowup -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


local notation "P" => OnePoint ℂ

/-- Integrate the actual pullback along the exceptional or the disjoint section. -/
@[expose] def period (j : Bool) (p : ↥(closedForms 2 Surface)) : ℝ :=
  topPowerIntegral Sphere.fubiniStudy_kahler (restrictForm j p)

theorem period_class (j : Bool) {p q : ↥(closedForms 2 Surface)}
    (h : classOf 2 Surface p = classOf 2 Surface q) :
    period j p = period j q := by
  apply topPowerIntegral_eq_of_class_eq
  rw [← restrictClass_apply,← restrictClass_apply,h]

theorem periods {p : ↥(closedForms 2 Surface)} {x y : ℝ} (h : classOf 2 Surface p = x • a + y • b) :
    period false p = -y ∧ period true p = x := by
  have he := h.trans (representative_class x y).symm
  rw [period_class false he,period_class true he,period,period,representative,
    restrict_E,restrict_H,topPowerIntegral_smul,topPowerIntegral_smul,
    Sphere.fubiniStudy_top_integral,pow_one,pow_one]
  constructor <;> field_simp
  ring

theorem square {w p : ↥(closedForms 2 Surface)} (hw : IsKahler w) {x y : ℝ}
    (h : classOf 2 Surface p = x • a + y • b) :
    topPowerIntegral hw p = x^2 - y^2 := by
  rw [topPowerIntegral_eq_of_class_eq hw (h.trans (representative_class x y).symm),
    representative,weighted_top]
  field_simp
  ring

/-- Polarization of the signed top-power integral on a complex surface. -/
@[expose] def intersection {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) (p q : ↥(closedForms 2 Surface)) : ℝ :=
  (topPowerIntegral hw (p + q) - topPowerIntegral hw p - topPowerIntegral hw q) / 2

theorem intersection_eq {w p q : ↥(closedForms 2 Surface)} (hw : IsKahler w) {x y r s : ℝ}
    (hp : classOf 2 Surface p = x • a + y • b)
    (hq : classOf 2 Surface q = r • a + s • b) :
    intersection hw p q = x*r - y*s := by
  have h : classOf 2 Surface (p + q) = (x+r) • a + (y+s) • b := by
    rw [map_add,hp,hq,add_smul,add_smul,add_add_add_comm]
  rw [intersection,square hw h,square hw hp,square hw hq]
  ring

theorem basis_intersections {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) :
    topPowerIntegral hw (representative 1 0) = 1 ∧
    topPowerIntegral hw (representative 0 1) = -1 ∧
    intersection hw (representative 1 0) (representative 0 1) = 0 ∧
    period false (representative 0 1) = -1 ∧ period false (representative 1 0) = 0 := by
  rw [square hw (representative_class 1 0),square hw (representative_class 0 1),
    intersection_eq hw (representative_class 1 0) (representative_class 0 1),
    (periods (representative_class 0 1)).1,(periods (representative_class 1 0)).1]
  norm_num

theorem coordinates_unique {p : ↥(closedForms 2 Surface)} {x y r s : ℝ}
    (hp : classOf 2 Surface p = x • a + y • b)
    (hq : classOf 2 Surface p = r • a + s • b) : x = r ∧ y = s :=
  ⟨(periods hp).2.symm.trans (periods hq).2,neg_injective ((periods hp).1.symm.trans (periods hq).1)⟩

end KAWA.Ruled
