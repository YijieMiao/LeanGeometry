module

public import RuledAtlas
public import RuledCov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coordinates from the punctured affine plane to the two ruling charts -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Topology Manifold
local notation "V" => (Fin 2 → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private def toPlane (x : Surface) : V := ![ratio 0 2 (blowdown x),ratio 1 2 (blowdown x)]

private def planeMap (i : Bool) (z : V) : V :=
  if i then ![z 1 * z 0,z 1] else ![z 1,z 1 * z 0]

private theorem toPlane_param (i : Bool) :
    toPlane ∘ param i false = planeMap i := by
  funext z
  cases i <;> simp [toPlane,planeMap,param,blowdown,ratio_mk,point]

private theorem planeMap_smooth (i : Bool) : ContDiff ℝ ∞ (planeMap i) := by
  cases i <;> apply contDiff_pi.mpr <;> intro k <;> fin_cases k <;> simp [planeMap] <;> fun_prop

private def fromPlane (i j : Bool) (p : V) : V :=
  ![p (baseSlot (!i)) / p (baseSlot i), if j then (p (baseSlot i))⁻¹ else p (baseSlot i)]

private theorem fromPlane_smooth (i j : Bool) (p : V) (hp : p (baseSlot i) ≠ 0) :
    ContDiffAt ℝ ∞ (fromPlane i j) p := by
  apply contDiffAt_pi.mpr
  intro k
  fin_cases k
  · change ContDiffAt ℝ ∞ (fun z : V ↦ z (baseSlot (!i)) / z (baseSlot i)) p
    have hc (l : Fin 2) : ContDiffAt ℂ ∞ (fun z : V ↦ z l) p := by fun_prop
    exact ((hc (baseSlot (!i))).div (hc (baseSlot i)) hp).restrict_scalars ℝ
  · cases j
    · exact (show ContDiffAt ℝ ∞ (fun z : V ↦ z (baseSlot i)) p by fun_prop)
    · change ContDiffAt ℝ ∞ (fun z : V ↦ (z (baseSlot i))⁻¹) p
      apply ContDiffAt.inv <;> first | fun_prop | exact hp

private theorem planeMap_slot (i : Bool) (z : V) :
    planeMap i z (baseSlot i) = z 1 := by cases i <;> rfl

private theorem fromPlane_transition (i j k l : Bool) (p : V)
    (hi : p (baseSlot i) ≠ 0) (hk : p (baseSlot k) ≠ 0) :
    (chart i j).val.symm (fromPlane i j p) ∈ (chart k l).val.source ∧
    (chart k l).val ((chart i j).val.symm (fromPlane i j p)) = fromPlane k l p := by
  rw [overlap,transition]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [direction,point,baseSlot,slot,fromPlane] at hi hk ⊢ <;>
    simp [hi,hk] <;>
    field_simp

private theorem fromPlane_eventually (i j k l : Bool) (p : V)
    (hi : p (baseSlot i) ≠ 0) (hk : p (baseSlot k) ≠ 0) :
    (((chart k l).val ∘ (chart i j).val.symm) ∘ fromPlane i j) =ᶠ[𝓝 p] fromPlane k l := by
  filter_upwards [(continuous_apply (baseSlot i)).continuousAt.eventually_ne hi,
    (continuous_apply (baseSlot k)).continuousAt.eventually_ne hk] with q hq hq'
  exact (fromPlane_transition i j k l q hq hq').2

private theorem fromPlane_left (i : Bool) (z : V) (hz : z 1 ≠ 0) :
    fromPlane i false (planeMap i z) = z := by
  ext k : 1
  cases i <;> fin_cases k <;> simp [fromPlane,planeMap,baseSlot,hz]

private theorem fromPlane_left_eventually (i : Bool) (z : V) (hz : z 1 ≠ 0) :
    fromPlane i false ∘ planeMap i =ᶠ[𝓝 z] id := by
  filter_upwards [(continuous_apply 1).continuousAt.eventually_ne hz] with x hx
  exact fromPlane_left i x hx

end KAWA.Ruled
