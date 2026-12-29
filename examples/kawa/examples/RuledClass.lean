module

public import RuledRicci
public import RuledKahler
public import RuledCone
public import BlowupNumerics
public import ClassLifespan
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Maximal existence on the blowup from the two strict inequalities -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


@[expose] def representative (x y : ℝ) : ↥(closedForms 2 Surface) :=
  ((x+y) / (2*Real.pi)) • ambientForm + (-y / (2*Real.pi)) • baseForm

theorem representative_class (x y : ℝ) :
    classOf 2 Surface (representative x y) = x • a + y • b := by
  rw [representative,map_add,map_smul,map_smul,b,a,div_eq_mul_inv,div_eq_mul_inv]
  module

theorem representative_kahler {x y : ℝ} (h : 0 < -y ∧ -y < x) :
    IsKahler (representative x y) :=
  weighted_kahler (div_pos (by linarith [h.2]) (by positivity))
    (div_pos h.1 (by positivity))

theorem cone (x y : ℝ) :
    x • a + y • b ∈ kahlerCone 2 Surface ↔ 0 < -y ∧ -y < x := by
  constructor
  · rw [← representative_class,representative,add_comm]
    intro h
    have hp := positive_coefficients _ _ metricMatrix_baseForm metricMatrix_ambientForm _ _ h
    have hπ : 0 < 2 * Real.pi := by positivity
    rw [lt_div_iff₀ hπ,lt_div_iff₀ hπ,zero_mul] at hp
    exact ⟨hp.1,by linarith [hp.2]⟩
  exact fun h ↦ ⟨_,representative_kahler h,representative_class x y⟩

theorem ray {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) {x y : ℝ}
    (h : classOf 2 Surface w = x • a + y • b) (t : ℝ) :
    classOf 2 Surface w - (2 * Real.pi * t) • firstChernClass w hw =
      (x - 6 * Real.pi * t) • a + (y + 2 * Real.pi * t) • b := by
  rw [h,chern]
  module

theorem ray_mem {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) {x y : ℝ}
    (h : classOf 2 Surface w = x • a + y • b) (t : ℝ) :
    classOf 2 Surface w - (2 * Real.pi * t) • firstChernClass w hw ∈ kahlerCone 2 Surface ↔
      t < Blowup.time x y := by
  rw [ray hw h,cone,Blowup.cone_at_iff_all]

theorem lifespan {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) {x y : ℝ}
    (h : classOf 2 Surface w = x • a + y • b) :
    flowTime w = ENNReal.ofReal (min ((x + y) / (4 * Real.pi)) (-y / (2 * Real.pi))) := by
  have hc := (cone x y).mp ⟨_,hw,h⟩
  exact flowTime_of_class_test hw fun t _ ↦ (ray_mem hw h t).trans
    (ENNReal.ofReal_lt_ofReal_iff (Blowup.time_pos hc)).symm

end KAWA.Ruled
