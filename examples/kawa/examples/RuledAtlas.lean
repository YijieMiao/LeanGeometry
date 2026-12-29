module

public import RuledCoordinates
import Mathlib.Tactic.FinCases

/-!
# Complex atlas on the first Hirzebruch surface

The four open affine patches cover the compact incidence surface. Every change
of coordinates is a pair of rational functions with nonzero denominators on
the actual overlap, so the resulting complex manifold is analytic.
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

theorem cover (x : Surface) : ∃ i j, x ∈ patch i j := by
  have hb : ∃ i, (base x).rep (baseSlot i) ≠ 0 := by
    by_contra! he
    apply (base x).rep_ne_zero
    ext k : 1
    fin_cases k
    · exact he false
    · exact he true
  obtain ⟨i,hi⟩ := hb
  refine ⟨i,?_⟩
  by_cases h : (blowdown x).rep 2 = 0
  · refine ⟨true,hi,?_⟩
    intro he
    have hx : (base x).rep 0 * (blowdown x).rep 1 =
        (base x).rep 1 * (blowdown x).rep 0 := x.property
    apply (blowdown x).rep_ne_zero
    cases i
    · change (blowdown x).rep 0 = 0 at he
      rw [he,mul_zero] at hx
      have h₁ := (mul_eq_zero.mp hx).resolve_left hi
      ext k : 1
      fin_cases k
      · exact he
      · exact h₁
      · exact h
    · change (blowdown x).rep 1 = 0 at he
      rw [he,mul_zero] at hx
      have h₀ := (mul_eq_zero.mp hx.symm).resolve_left hi
      ext k : 1
      fin_cases k
      · exact h₀
      · exact he
      · exact h
  exact ⟨false,hi,h⟩

@[expose] def affine (i j : Bool) : OpenPartialHomeomorph Surface V where
  toFun := coords i j
  invFun := param i j
  source := patch i j
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := param_mem i j z
  left_inv' := param_coords i j
  right_inv' z _ := coords_param_self i j z
  open_source := patch_open i j
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_coords i j
  continuousOn_invFun := (continuous_param i j).continuousOn

instance instCharted : ChartedSpace V Surface where
  atlas := {e | ∃ i j, e = affine i j}
  chartAt x := affine (cover x).choose (cover x).choose_spec.choose
  mem_chart_source x := (cover x).choose_spec.choose_spec
  chart_mem_atlas _ := ⟨_,_,rfl⟩

@[expose] def chart (i j : Bool) : Chart 2 Surface := ⟨affine i j,i,j,rfl⟩

theorem chart_cases (e : Chart 2 Surface) : ∃ i j, e = chart i j := by
  obtain ⟨i,j,h⟩ := e.property
  exact ⟨i,j,Subtype.ext h⟩

theorem target_eq (e : Chart 2 Surface) : e.val.target = univ := by
  obtain ⟨i,j,rfl⟩ := chart_cases e
  rfl

theorem chart_symm (i j : Bool) (z : V) : (chart i j).val.symm z = param i j z := rfl

theorem overlap (i j k l : Bool) (z : V) :
    (chart i j).val.symm z ∈ (chart k l).val.source ↔
      direction i z (baseSlot k) ≠ 0 ∧ point i j z (slot k l) ≠ 0 :=
  patch_iff i j k l z

theorem transition (i j k l : Bool) (z : V) :
    (chart k l).val ((chart i j).val.symm z) =
      ![direction i z (baseSlot (!k)) / direction i z (baseSlot k),
        point i j z (slot k (!l)) / point i j z (slot k l)] :=
  coords_param i j k l z

theorem transition_first (z : V) :
    (chart true false).val ((chart false false).val.symm z) = ![(z 0)⁻¹,z 0 * z 1] := by
  rw [transition]
  simp [direction,baseSlot,point,slot,mul_comm]

theorem transition_fiber (i : Bool) (z : V) :
    (chart i true).val ((chart i false).val.symm z) = ![z 0,(z 1)⁻¹] := by
  rw [transition]
  cases i <;> simp [direction,baseSlot,point,slot]

theorem direction_smooth (i : Bool) (k : Fin 2) :
    ContDiff ℂ ω (fun z ↦ direction i z k) := by
  cases i <;> fin_cases k <;> simp [direction] <;> fun_prop

theorem point_smooth (i j : Bool) (k : Fin 3) :
    ContDiff ℂ ω (fun z ↦ point i j z k) := by
  cases i <;> cases j <;> fin_cases k <;> simp [point] <;> fun_prop

theorem transition_smooth (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    ContDiffAt ℂ ω ((chart k l).val ∘ (chart i j).val.symm) z := by
  obtain ⟨h₁,h₂⟩ := (overlap i j k l z).mp h
  simp only [Function.comp_def,transition]
  apply contDiffAt_pi.mpr
  intro r
  fin_cases r
  · exact (direction_smooth i (baseSlot (!k))).contDiffAt.div
      (direction_smooth i (baseSlot k)).contDiffAt h₁
  · exact (point_smooth i j (slot k (!l))).contDiffAt.div
      (point_smooth i j (slot k l)).contDiffAt h₂

instance instManifold : IsManifold 𝓘(ℂ,V) ω Surface := by
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  obtain ⟨i,j,rfl⟩ := he
  obtain ⟨k,l,rfl⟩ := hf
  exact (transition_smooth i j k l z hz.1.2).contDiffWithinAt

instance instPathConnected : PathConnectedSpace Surface := by
  let p := param false false ![1,1]
  have hp (i j : Bool) : p ∈ patch i j := by
    dsimp only [p]
    rw [patch_iff]
    cases i <;> cases j <;> simp [direction,point,baseSlot,slot]
  have hj (x : Surface) : Joined x p := by
    obtain ⟨i,j,h⟩ := cover x
    have ha := (PathConnectedSpace.joined (coords i j x) (coords i j p)).map
      (continuous_param i j)
    rwa [param_coords i j x h,param_coords i j p (hp i j)] at ha
  exact ⟨⟨p⟩,fun x y ↦ (hj x).trans (hj y).symm⟩

instance instSecondCountable : SecondCountableTopology Surface :=
  ChartedSpace.secondCountable_of_sigmaCompact V Surface

end KAWA.Ruled
