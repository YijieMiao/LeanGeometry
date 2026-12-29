module

public import RuledContraction
public import RuledAtlas
import Mathlib.Tactic.FinCases

/-!
# Naturality of the vertical homotopy in each line bundle

For either choice of fiber patch the coordinate changes commute with
fiber dilations. Differentiating in the dilation and in the input point
separately gives the two tangent-vector identities needed for contraction.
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

set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

@[expose] def horizontal : V →L[ℝ] V :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0:Fin 2),0]

@[expose] def vertical : V →L[ℝ] V :=
  ContinuousLinearMap.pi ![0,ContinuousLinearMap.proj (1:Fin 2)]

theorem horizontal_apply (z : V) : horizontal z = ![z 0,0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem vertical_apply (z : V) : vertical z = ![0,z 1] := by
  ext i : 1
  fin_cases i <;> rfl

theorem horizontal_add_vertical : horizontal + vertical = ContinuousLinearMap.id ℝ V := by
  ext z i : 2
  fin_cases i <;> simp [horizontal_apply,vertical_apply]

theorem segment_apply (t : ℝ) (z : V) :
    segment horizontal vertical t z = ![z 0,t • z 1] := by
  ext i : 1
  fin_cases i <;> simp [segment,horizontal_apply,vertical_apply]

theorem segment_overlap (i j k : Bool) (z : V) (t : ℝ) :
    (chart i j).val.symm (segment horizontal vertical t z) ∈ (chart k j).val.source ↔
      (chart i j).val.symm z ∈ (chart k j).val.source := by
  rw [overlap,overlap,segment_apply]
  cases i <;> cases j <;> cases k <;> rfl

theorem segment_change (i j k : Bool) (z : V) (t : ℝ) :
    (chart k j).val ((chart i j).val.symm (segment horizontal vertical t z)) =
      segment horizontal vertical t ((chart k j).val ((chart i j).val.symm z)) := by
  rw [transition,segment_apply,segment_apply,transition]
  cases i <;> cases j <;> cases k <;>
    simp [direction,baseSlot,point,slot,Complex.real_smul,mul_assoc,mul_div_assoc]

private theorem fiber_deriv (z : V) (t : ℝ) :
    HasDerivAt (fun s ↦ segment horizontal vertical s z) (vertical z) t := by
  simpa only [segment,add_apply,smul_apply,one_smul,id_eq] using
    (((hasDerivAt_id' t).smul_const (vertical z)).const_add (horizontal z))

theorem vertical_change (i j k : Bool) (z : V)
    (hz : (chart i j).val.symm z ∈ (chart k j).val.source) (t : ℝ) :
    fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) (segment horizontal vertical t z)
      (vertical z) = vertical ((chart k j).val ((chart i j).val.symm z)) := by
  have h := (segment_overlap i j k z t).mpr hz
  have hd := (transition_smooth i j k j _ h).differentiableAt (by simp)
  have he := (hd.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (fiber_deriv z t)
  rw [hd.fderiv_restrictScalars ℝ] at he
  simp only [Function.comp_def,segment_change] at he
  exact he.unique (fiber_deriv _ t)

theorem segment_change_deriv (i j k : Bool) (z : V)
    (hz : (chart i j).val.symm z ∈ (chart k j).val.source) (v : V) (t : ℝ) :
    fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) (segment horizontal vertical t z)
      (segment horizontal vertical t v) =
    segment horizontal vertical t (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) := by
  let L := segment horizontal vertical t
  let F := (chart k j).val ∘ (chart i j).val.symm
  have h := (segment_overlap i j k z t).mpr hz
  have hp : DifferentiableAt ℂ F (L z) :=
    (transition_smooth i j k j _ h).differentiableAt (by simp)
  have hq : DifferentiableAt ℂ F z :=
    (transition_smooth i j k j _ hz).differentiableAt (by simp)
  have he : F ∘ L = L ∘ F := funext fun y ↦ segment_change i j k y t
  have h₁ := ((hp.restrictScalars ℝ).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have h₂ := (L.hasFDerivAt.comp z (hq.restrictScalars ℝ).hasFDerivAt).fderiv
  rw [hp.fderiv_restrictScalars ℝ,he] at h₁
  rw [hq.fderiv_restrictScalars ℝ] at h₂
  exact DFunLike.congr_fun (h₁.symm.trans h₂) v

theorem kernel_change (w : ↥(closedForms 2 Surface)) (i j k : Bool) (z : V)
    (hz : (chart i j).val.symm z ∈ (chart k j).val.source) (v : V) (t : ℝ) :
    kernel (w.val (chart i j)) horizontal vertical z t v =
    kernel (w.val (chart k j)) horizontal vertical ((chart k j).val ((chart i j).val.symm z)) t
      (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) := by
  have h := (segment_overlap i j k z t).mpr hz
  simp only [kernel,ContinuousLinearMap.comp_apply,dualPair_apply]
  rw [w.property.2.2 _ _ _ (by rw [target_eq]; trivial) h,vertical_change i j k z hz,
    segment_change_deriv i j k z hz,segment_change]

end KAWA.Ruled
