module

public import RuledIncidence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Four affine parametrizations of the blowup

The first index chooses A or B to normalize the direction [A:B].
The second chooses Z or the corresponding one of X,Y to normalize
[X:Y:Z]. In particular the first patch is ([1:z], [w:wz:1]).
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)

set_option maxHeartbeats 700000

@[expose] def baseSlot (i : Bool) : Fin 2 := if i then 1 else 0

@[expose] def slot (i j : Bool) : Fin 3 := if j then (if i then 1 else 0) else 2

@[expose] def patch (i j : Bool) : Set Surface :=
  {x | (base x).rep (baseSlot i) ≠ 0 ∧ (blowdown x).rep (slot i j) ≠ 0}

@[expose] def coords (i j : Bool) (x : Surface) : V :=
  ![ratio (baseSlot (!i)) (baseSlot i) (base x),ratio (slot i (!j)) (slot i j) (blowdown x)]

@[expose] def direction (i : Bool) (z : V) : V := if i then ![z 0,1] else ![1,z 0]

@[expose] def point (i j : Bool) (z : V) : W :=
  let t := if j then 1 else z 1
  let s := if j then z 1 else 1
  if i then ![t * z 0,t,s] else ![t,t * z 0,s]

theorem direction_ne (i : Bool) (z : V) : direction i z ≠ 0 := by
  cases i <;> simp [direction]

theorem point_ne (i j : Bool) (z : V) : point i j z ≠ 0 := by
  cases i <;> cases j <;> simp [point]

@[expose] def param (i j : Bool) (z : V) : Surface :=
  ⟨(mk ℂ (direction i z) (direction_ne i z),mk ℂ (point i j z) (point_ne i j z)),by
    rw [incident_mk_iff]
    cases i <;> cases j <;> simp [direction,point,mul_comm]⟩

theorem patch_iff (i j k l : Bool) (z : V) :
    param i j z ∈ patch k l ↔ direction i z (baseSlot k) ≠ 0 ∧ point i j z (slot k l) ≠ 0 := by
  simp only [param,patch,base,blowdown,mem_ofPred_eq,rep_ne_mk]

theorem param_mem (i j : Bool) (z : V) : param i j z ∈ patch i j := by
  rw [patch_iff]
  cases i <;> cases j <;> simp [direction,baseSlot,point,slot]

theorem coords_param (i j k l : Bool) (z : V) :
    coords k l (param i j z) =
      ![direction i z (baseSlot (!k)) / direction i z (baseSlot k),
        point i j z (slot k (!l)) / point i j z (slot k l)] := by
  simp only [coords,param,base,blowdown,ratio_mk]

theorem coords_param_self (i j : Bool) (z : V) : coords i j (param i j z) = z := by
  rw [coords_param]
  ext k : 1
  cases i <;> cases j <;> fin_cases k <;> simp [direction,baseSlot,point,slot]

theorem param_coords (i j : Bool) (x : Surface) (h : x ∈ patch i j) :
    param i j (coords i j x) = x := by
  obtain ⟨h₁,h₂⟩ := h
  have hx : (base x).rep 0 * (blowdown x).rep 1 =
      (base x).rep 1 * (blowdown x).rep 0 := x.property
  apply Subtype.ext
  apply Prod.ext
  · change mk ℂ (direction i (coords i j x)) _ = base x
    refine Eq.trans ?_ (mk_rep (base x))
    rw [mk_eq_mk_iff']
    refine ⟨((base x).rep (baseSlot i))⁻¹,?_⟩
    ext k : 1
    cases i <;> fin_cases k <;> simp [direction,coords,ratio,baseSlot] at h₁ ⊢ <;> field_simp
  · change mk ℂ (point i j (coords i j x)) _ = blowdown x
    refine Eq.trans ?_ (mk_rep (blowdown x))
    rw [mk_eq_mk_iff']
    refine ⟨((blowdown x).rep (slot i j))⁻¹,?_⟩
    ext k : 1
    cases i <;> cases j <;> fin_cases k <;>
      simp [point,coords,ratio,baseSlot,slot] at h₁ h₂ ⊢ <;>
      field_simp <;> ring_nf at hx ⊢ <;> first | exact hx | exact hx.symm

theorem patch_open (i j : Bool) : IsOpen (patch i j) :=
  ((open_nonvanishing (baseSlot i)).preimage continuous_base).inter
    ((open_nonvanishing (slot i j)).preimage continuous_blowdown)

theorem continuousOn_coords (i j : Bool) : ContinuousOn (coords i j) (patch i j) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro k
  fin_cases k
  · exact (continuousAt_ratio _ _ _ hx.1).comp continuous_base.continuousAt
  · exact (continuousAt_ratio _ _ _ hx.2).comp continuous_blowdown.continuousAt

theorem continuous_param (i j : Bool) : Continuous (param i j) := by
  have h₁ : Continuous (direction i) := by
    apply continuous_pi
    intro k
    cases i <;> fin_cases k <;> simp [direction] <;> fun_prop
  have h₂ : Continuous (point i j) := by
    apply continuous_pi
    intro k
    cases i <;> cases j <;> fin_cases k <;> simp [point] <;> fun_prop
  exact ((continuous_mk h₁ (direction_ne i)).prodMk
    (continuous_mk h₂ (point_ne i j))).subtype_mk _

end KAWA.Ruled
