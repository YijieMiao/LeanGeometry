module

public import RuledIndex
public import RuledLevi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Changes of the two homogeneous squared norms on the incidence surface -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 4500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem weights (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    baseD z = Complex.normSq (direction i z (baseSlot k)) *
      baseD ((chart k l).val ((chart i j).val.symm z)) ∧
    ambientD j z = Complex.normSq (point i j z (slot k l)) *
      ambientD l ((chart k l).val ((chart i j).val.symm z)) := by
  rw [overlap] at h
  rw [transition]
  by_cases h₁ : z 0 = 0 <;> by_cases h₂ : z 1 = 0 <;>
    cases i <;> cases j <;> cases k <;> cases l <;>
    simp [h₁,h₂,direction,point,baseSlot,slot,ambientD,baseD,Complex.normSq_eq_norm_sq] at h ⊢ <;>
    (try constructor) <;> field_simp <;> ring

end KAWA.Ruled
