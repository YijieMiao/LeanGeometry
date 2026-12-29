module

public import ProductAtlas
public import FubiniStudy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The two Fubini–Study pullbacks on the product of projective lines

In each affine product chart the projected logarithmic potential yields
a global closed form. Its evaluation is the pullback on tangent vectors
under the corresponding projection. The two weighted forms give exactly
the diagonal product metric in Tosatti, KAWA Example 3.15.
-/

public section
noncomputable section
namespace KAWA.SphereProduct

open Matrix Complex Set
open scoped Manifold ContDiff ComplexOrder

local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "U" => (Fin 1 → ℂ)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

private theorem log_smooth (z : U) :
    ContDiffAt ℝ ∞ (fun y : U ↦ Real.log (1 + ‖y 0‖ ^ 2)) z :=
  (contDiffAt_const.add (curve_norm_sq_smooth z)).log (by positivity)

private theorem log_proj_smooth (i : Fin 2) (z : V) :
    ContDiffAt ℝ ∞ (fun w : V ↦ Real.log (1 + ‖w i‖ ^ 2)) z :=
  (log_smooth (coord i z)).comp z ((coordL i).contDiff.contDiffAt.restrict_scalars ℝ)

private theorem log_proj_pull (i : Fin 2) (e : Chart 2 S) (z u v : V) :
    localDDC (fun w : V ↦ Real.log (1 + ‖w i‖ ^ 2)) z ![u, v] =
      Sphere.fubiniStudy.val (side e i) (coord i z) ![coord i u, coord i v] := by
  rw [Sphere.fubiniStudy_local]
  have hd := extDeriv_dC_comp_complex (F := ⇑(coordL i)) (a := z)
    ((log_smooth (coord i z)).of_le (by simp)) (coordL i).contDiff.contDiffAt u v
  rw [(coordL i).fderiv] at hd
  exact hd

private def pullRaw (i : Fin 2) : RawForm 2 S :=
  fun _ ↦ localDDC (fun w : V ↦ Real.log (1 + ‖w i‖ ^ 2))

private theorem pullRaw_mem (i : Fin 2) : pullRaw i ∈ closedForms 2 S := by
  refine ⟨?_,?_,?_⟩
  · intro e z hz
    exact (hz (by rw [target_eq]; trivial)).elim
  · intro _ z _
    have hd := log_proj_smooth i z
    have h₂ := hd.of_le (m := 2) (by simp)
    refine ⟨contDiffAt_extDeriv_dC hd, extDeriv_extDeriv_dC_at (hd.of_le (by simp)),
      _, isHermitian_leviMatrix h₂, ?_⟩
    intro u v
    unfold pullRaw localDDC
    rw [extDeriv_dC_eq h₂, dotProduct_leviMatrix]
  · intro e f z _ hx u v
    have hE : coord i z ∈ (side e i).val.target := by rw [Sphere.target_eq]; trivial
    unfold pullRaw
    rw [log_proj_pull i e, log_proj_pull i f, coord_fderiv e f z hx, coord_fderiv e f z hx,
      coord_apply f, projection_symm]
    exact Sphere.fubiniStudy.property.2.2 _ _ _ hE (coord_mem e f z hx i) _ _

/-- The Fubini–Study form pulled back by the i-th projection. -/
def fsPull (i : Fin 2) : ↥(closedForms 2 S) := ⟨pullRaw i, pullRaw_mem i⟩

theorem fsPull_local (i : Fin 2) (e : Chart 2 S) (z : V) :
    (fsPull i).val e z = localDDC (fun w : V ↦ Real.log (1 + ‖w i‖ ^ 2)) z := by
  rfl

theorem fsPull_apply (i : Fin 2) (e : Chart 2 S) (z u v : V) :
    (fsPull i).val e z ![u,v] =
      Sphere.fubiniStudy.val (side e i) (coord i z) ![coord i u, coord i v] :=
  log_proj_pull i e z u v

theorem fsPull_matrix (i : Fin 2) (e : Chart 2 S) (z : V) :
    metricMatrix (fsPull i) e z =
      Matrix.single i i (((1 + ‖z i‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
  apply metricMatrix_eq_of_eval
  intro u v
  have hE : coord i z ∈ (side e i).val.target := by rw [Sphere.target_eq]; trivial
  rw [fsPull_apply, metricMatrix_eval Sphere.fubiniStudy _ hE]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Sphere.fubiniStudy_coefficient,
    Pi.star_apply, coord]
  fin_cases i <;> simp [Fin.sum_univ_two, Matrix.single_apply]

theorem product_metricMatrix (r s : ℝ) (e : Chart 2 S) (z : V) :
    metricMatrix (r • fsPull 0 + s • fsPull 1) e z =
      Matrix.diagonal (fun i ↦ ((![r,s] i * (1 + ‖z i‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) := by
  rw [metricMatrix_add, metricMatrix_smul, metricMatrix_smul, fsPull_matrix, fsPull_matrix]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Complex.real_smul]

theorem product_det (r s : ℝ) (e : Chart 2 S) (z : V) :
    (metricMatrix (r • fsPull 0 + s • fsPull 1) e z).det.re =
      r * s * ((1 + ‖z 0‖ ^ 2)⁻¹ ^ 2 * (1 + ‖z 1‖ ^ 2)⁻¹ ^ 2) := by
  rw [product_metricMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_mul, ofReal_re]
  ring

theorem product_kahler {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsKahler (r • fsPull 0 + s • fsPull 1) := by
  apply (isKahler_iff_posDef _).mpr
  intro e z hz
  refine ⟨metricMatrix _ e z,?_,metricMatrix_eval _ e hz⟩
  rw [product_metricMatrix, posDef_diagonal_iff]
  intro i
  rw [Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_,rfl⟩
  have hi : 0 < ![r,s] i := by fin_cases i <;> assumption
  positivity

theorem prod_kahler : IsKahler (fsPull 0 + fsPull 1) := by
  simpa only [one_smul] using product_kahler zero_lt_one zero_lt_one

end KAWA.SphereProduct
