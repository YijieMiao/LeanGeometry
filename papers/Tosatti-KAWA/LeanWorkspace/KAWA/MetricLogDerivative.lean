module

public import LeanWorkspace.KAWA.JacobiDet
public import LeanWorkspace.KAWA.MetricTrace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First derivatives of the metric in KAWA §2.2

Matrix derivatives use the elementwise norm throughout. Positivity holds in
an entire chart neighborhood, so differentiating the positive real determinant
and then including it in ℂ agrees with differentiating the complex determinant.
-/

public section
namespace KAWA

open Matrix Filter
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise Topology

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

section MatrixDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → Matrix (Fin n) (Fin n) ℂ} {x : E}

private noncomputable def matrixEntry (i j : Fin n) : M →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj i)

/-- Taking an entry preserves differentiability. -/
theorem differentiableAt_matrix_entry (hf : DifferentiableAt ℝ f x) (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ f y i j) x :=
  (matrixEntry i j).differentiableAt.comp x hf

/-- Taking an entry commutes with the directional derivative. -/
theorem fderiv_matrix_entry_apply (hf : DifferentiableAt ℝ f x) (i j : Fin n) (v : E) :
    fderiv ℝ (fun y ↦ f y i j) x v = fderiv ℝ f x v i j := by
  have h : HasFDerivAt (fun y ↦ f y i j) ((matrixEntry i j).comp (fderiv ℝ f x)) x :=
    (matrixEntry i j).hasFDerivAt.comp x hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Matrix multiplication preserves differentiability for the elementwise norm. -/
theorem differentiableAt_matrix_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := by
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_matrix_entry hf i k).mul (differentiableAt_matrix_entry hg k j)

/-- The product rule keeps the two matrix factors in their original order. -/
theorem fderiv_matrix_mul_apply (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : E) : fderiv ℝ (fun y ↦ f y * g y) x v =
      fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  refine Matrix.ext fun i j ↦ ?_
  rw [← fderiv_matrix_entry_apply (differentiableAt_matrix_mul hf hg)]
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [fderiv_fun_sum, _root_.sum_apply, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_fun_mul (differentiableAt_matrix_entry hf i k)
      (differentiableAt_matrix_entry hg k j)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, fderiv_matrix_entry_apply hf,
      fderiv_matrix_entry_apply hg]
    exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))
  · exact fun k _ ↦
      (differentiableAt_matrix_entry hf i k).mul (differentiableAt_matrix_entry hg k j)

end MatrixDerivative

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}

/-- Jacobi's formula applied to the real logarithm of the metric determinant.
This complex equality also asserts that the right hand side is real. -/
theorem metricMatrix_log_det_fderiv (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    (fderiv ℝ (fun u ↦ Real.log (metricMatrix w e u).det.re) z v : ℂ) =
      ((metricMatrix w e z)⁻¹ * fderiv ℝ (metricMatrix w e) z v).trace := by
  have hf := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have hd := ((metricMatrix_det_smooth hw e hz).differentiableAt (by simp)).hasFDerivAt
  have hi := (metricMatrix_posDef hw e hz).det_pos.ne'
  have heq : (fun y ↦ (metricMatrix w e y).det) =ᶠ[𝓝 z]
      Complex.ofRealCLM ∘ (fun y ↦ (metricMatrix w e y).det.re) := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    exact (metricMatrix_det_real hw e hy).symm
  have hdc := (Complex.ofRealCLM.hasFDerivAt.comp z hd).congr_of_eventuallyEq heq
  have hj := fderiv_det_apply hf (isUnit_iff_ne_zero.mpr hi) v
  rw [hdc.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hj
  rw [(hd.log (metricMatrix_det_pos hw e hz).ne').fderiv, _root_.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, metricMatrix_det_real hw e hz, hj, inv_mul_cancel_left₀ hi]

/-- The inverse matrix is differentiable on the open chart target. -/
theorem metricMatrix_inv_differentiableAt (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    DifferentiableAt ℝ (fun u ↦ (metricMatrix w e u)⁻¹) z := by
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  exact (metricMatrix_inv_smooth hw e hz i j).differentiableAt (by simp)

/-- The differential of the inverse is obtained by differentiating the local
identity H H⁻¹ = 1, retaining the noncommuting factors in order. -/
theorem metricMatrix_inv_fderiv (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    fderiv ℝ (fun u ↦ (metricMatrix w e u)⁻¹) z v =
      -((metricMatrix w e z)⁻¹ * fderiv ℝ (metricMatrix w e) z v * (metricMatrix w e z)⁻¹) := by
  have hi {u : V} (hu : u ∈ e.val.target) : IsUnit (metricMatrix w e u).det :=
    isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e hu).det_pos.ne'
  have heq : (fun u ↦ metricMatrix w e u * (metricMatrix w e u)⁻¹) =ᶠ[𝓝 z]
      Function.const V (1 : M) := by
    filter_upwards [e.val.open_target.mem_nhds hz] with u hu
    exact Matrix.mul_nonsing_inv _ (hi hu)
  have hf := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have hp := fderiv_matrix_mul_apply hf (metricMatrix_inv_differentiableAt hw e hz) v
  rw [heq.fderiv_eq, fderiv_const, Pi.zero_apply, _root_.zero_apply] at hp
  have hh := congrArg ((metricMatrix w e z)⁻¹ * ·) hp
  rw [Matrix.mul_zero, Matrix.mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ (hi hz),
    ← Matrix.mul_assoc] at hh
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hh.symm)

end KAWA
