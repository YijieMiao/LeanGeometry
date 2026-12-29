module

public import RuledAtlas
public import LeanGeometry.Geometry.Complex.ChartJacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-!
# Jacobian of the four standard coordinate changes

The Jacobian matrix is triangular. The diagonal factors come from the
derivative of the direction and from the fiber derivative with direction
held fixed. Their determinants exhibit the anticanonical transition.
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

set_option maxHeartbeats 900000

private theorem derivative_quotient {f g : V → ℂ} {z : V}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (h : g z ≠ 0) (v : V) :
    fderiv ℂ (fun x ↦ f x / g x) z v =
      (fderiv ℂ f z v * g z - f z * fderiv ℂ g z v) / (g z)^2 := by
  have hd : HasFDerivAt (fun x ↦ (g x)⁻¹) _ z := (hasDerivAt_inv h).comp_hasFDerivAt z hg.hasFDerivAt
  simp only [div_eq_mul_inv]
  rw [fderiv_fun_mul hf hd.differentiableAt,hd.fderiv]
  change f z * (-(g z ^ 2)⁻¹ * fderiv ℂ g z v) + (g z)⁻¹ * fderiv ℂ f z v = _
  field_simp
  ring

private theorem derivative_eval (i : Fin 2) (z v : V) :
    fderiv ℂ (fun x : V ↦ x i) z v = v i :=
  DFunLike.congr_fun (hasFDerivAt_apply (𝕜 := ℂ) i z).fderiv v

private theorem derivative_prod (z v : V) :
    fderiv ℂ (fun x : V ↦ x 1 * x 0) z v = z 1 * v 0 + z 0 * v 1 := by
  rw [fderiv_fun_mul (hasFDerivAt_apply (𝕜 := ℂ) 1 z).differentiableAt
    (hasFDerivAt_apply (𝕜 := ℂ) 0 z).differentiableAt,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,derivative_eval,derivative_eval]

theorem derivative_base (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) (v : V) :
    fderiv ℂ ((chart k l).val ∘ (chart i j).val.symm) z v 0 =
      (if i = k then 1 else -1 : ℂ) * v 0 / direction i z (baseSlot k)^2 := by
  have hd := (transition_smooth i j k l z h).differentiableAt (by simp)
  refine Eq.trans (DFunLike.congr_fun (fderiv_apply hd 0) v).symm ?_
  simp only [Function.comp_apply,transition,Matrix.cons_val_zero]
  rw [derivative_quotient ((direction_smooth i (baseSlot (!k))).differentiable (by simp) z)
    ((direction_smooth i (baseSlot k)).differentiable (by simp) z)
    ((overlap i j k l z).mp h).1]
  cases i <;> cases k <;> simp [direction,baseSlot,derivative_eval]

theorem derivative_fiber (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    fderiv ℂ ((chart k l).val ∘ (chart i j).val.symm) z (Pi.single 1 1) 1 =
      (if j = l then 1 else -1 : ℂ) * direction i z (baseSlot k) / point i j z (slot k l)^2 := by
  have hd := (transition_smooth i j k l z h).differentiableAt (by simp)
  refine Eq.trans (DFunLike.congr_fun (fderiv_apply hd 1) (Pi.single 1 1)).symm ?_
  simp only [Function.comp_apply,transition,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [derivative_quotient ((point_smooth i j (slot k (!l))).differentiable (by simp) z)
    ((point_smooth i j (slot k l)).differentiable (by simp) z) ((overlap i j k l z).mp h).2]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [direction,baseSlot,point,slot,derivative_eval,derivative_prod]

theorem jac (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    chartJac (chart i j) (chart k l) z =
      ((if i = k then 1 else -1) * (if j = l then 1 else -1) : ℂ) /
        (direction i z (baseSlot k) * point i j z (slot k l)^2) := by
  obtain ⟨h₁,h₂⟩ := (overlap i j k l z).mp h
  simp only [chartJac,Matrix.det_fin_two,LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe,derivative_base i j k l z h,derivative_fiber i j k l z h]
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne (show (0:Fin 2) ≠ 1 by decide),mul_zero,
    zero_div,zero_mul,sub_zero,mul_one]
  field_simp

end KAWA.Ruled
