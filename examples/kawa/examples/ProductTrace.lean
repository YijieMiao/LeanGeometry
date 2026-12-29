module

public import ProductForms
public import CurveClass
public import LeanGeometry.Geometry.Kahler.Pluriharmonic
public import LeanGeometry.Geometry.Kahler.Stokes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Two independent traces recover the diagonal entries of a form on the product -/

public section
noncomputable section
namespace KAWA.SphereProduct
open Set Filter
open scoped ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), S; 𝓘(ℝ, ℝ), ℝ⟯
local notation "d(" z "," i ")" => (1 + ‖z i‖ ^ 2)⁻¹ ^ 2
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem weighted_trace (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (e : Chart 2 S) (z : V)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((metricMatrix (r • fsPull 0 + s • fsPull 1) e z)⁻¹ * B).trace =
      B 0 0 / Complex.ofReal (r * d(z,0)) + B 1 1 / Complex.ofReal (s * d(z,1)) := by
  let v : Fin 2 → ℂ := fun i ↦ ((![r,s] i * d(z,i) : ℝ) : ℂ)
  have hn (i : Fin 2) : v i ≠ 0 := by
    fin_cases i <;> simp only [v,Matrix.cons_val_zero,Matrix.cons_val_one,
      Fin.zero_eta,Fin.mk_one] <;> apply Complex.ofReal_ne_zero.mpr <;> positivity
  have hi : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext (fun i ↦ mul_inv_cancel₀ (hn i)))).trans
      Matrix.diagonal_one
  rw [product_metricMatrix,hi,Matrix.trace_fin_two,Matrix.diagonal_mul,Matrix.diagonal_mul]
  simp only [v,Matrix.cons_val_zero,Matrix.cons_val_one,div_eq_mul_inv,mul_comm]

theorem prod_trace (e : Chart 2 S) (z : V) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((metricMatrix (fsPull 0 + fsPull 1) e z)⁻¹ * B).trace =
      B 0 0 / Complex.ofReal (d(z,0)) + B 1 1 / Complex.ofReal (d(z,1)) := by
  simpa only [one_smul,one_mul] using weighted_trace 1 1 zero_lt_one zero_lt_one e z B

/-- This global smooth function is the ratio of the first diagonal
coefficient to the Fubini–Study coefficient in that direction. -/
@[expose] def firstRatio (a : ↥(closedForms 2 S)) : FunR :=
  (2 : ℝ) • metricTrace (product_kahler zero_lt_one (show (0 : ℝ) < 2 by norm_num)) a -
    metricTrace prod_kahler a

theorem firstRatio_eq (a : ↥(closedForms 2 S)) (e : Chart 2 S) (z : V) :
    (firstRatio a (e.val.symm z) : ℂ) =
      metricMatrix a e z 0 0 / Complex.ofReal (d(z,0)) := by
  have hz : z ∈ e.val.target := (target_eq e).symm ▸ mem_univ z
  have he := metricTrace_apply (product_kahler zero_lt_one (show (0 : ℝ) < 2 by norm_num)) a e hz
  rw [weighted_trace 1 2 zero_lt_one (by norm_num),one_mul] at he
  have h := metricTrace_apply prod_kahler a e hz
  rw [prod_trace] at h
  change (↑((2 : ℝ) * metricTrace (product_kahler zero_lt_one (show (0 : ℝ) < 2 by norm_num))
    a (e.val.symm z) - metricTrace prod_kahler a (e.val.symm z)) : ℂ) = _
  rw [Complex.ofReal_sub,Complex.ofReal_mul,he,h,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [div_mul_eq_div_div]
  ring

end KAWA.SphereProduct
