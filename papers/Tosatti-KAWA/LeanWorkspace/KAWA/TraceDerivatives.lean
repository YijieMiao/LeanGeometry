module

public import LeanWorkspace.KAWA.LoweredCurvature
public import LeanWorkspace.KAWA.MetricConjugate
import Mathlib.Tactic.Abel

/-!
# Two spatial derivatives of the relative trace in Theorem 3.9

The reference metric H and the second metric G are arbitrary Kähler metrics.
The row index of each matrix is antiholomorphic. We keep the matrix order
throughout the computation in an arbitrary holomorphic chart.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise ComplexOrder ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "Mat(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Covariant derivative of G in a holomorphic coordinate direction for the
Chern connection of H. Its row q and column i give ∇⁰ₖ gᵢq̄. -/
@[expose] noncomputable def relativeMetricDerivative (w₀ w : ↥(closedForms n X))
    (e : Chart n X) (z : V(n)) (k : Fin n) : Mat(n) :=
  wirtinger (metricMatrix w e) z (Pi.single k 1) - metricMatrix w e z * chernSymbol w₀ e z k

private theorem wirtinger_matrix_mul {f g : V(n) → Mat(n)} {z : V(n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V(n)) :
    wirtinger (fun y ↦ f y * g y) z v =
      wirtinger f z v * g z + f z * wirtinger g z v := by
  unfold wirtinger
  erw [fderiv_matrix_mul_apply hf hg v, fderiv_matrix_mul_apply hf hg (I • v)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub]
  exact add_sub_add_comm _ _ _ _

private theorem wirtingerBar_matrix_sub {f g : V(n) → Mat(n)} {z : V(n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V(n)) :
    wirtingerBar (fun y ↦ f y - g y) z v = wirtingerBar f z v - wirtingerBar g z v := by
  unfold wirtingerBar
  erw [fderiv_fun_sub hf hg]
  simp only [_root_.sub_apply, smul_add, smul_sub]
  abel

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [CompactSpace X] [T2Space X]
variable {w₀ w : ↥(closedForms n X)}

/-- In the holomorphic derivative of H⁻¹, the connection acts from the left. -/
private theorem metricMatrix_inv_wirtinger (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (k : Fin n) :
    wirtinger (fun y ↦ (metricMatrix w e y)⁻¹) z (Pi.single k 1) =
      -(chernSymbol w e z k * (metricMatrix w e z)⁻¹) := by
  unfold chernSymbol wirtinger
  erw [metricMatrix_inv_fderiv hw e hz, metricMatrix_inv_fderiv hw e hz]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_neg]
  abel

/-- In the conjugate direction the adjoint connection acts from the right. -/
private theorem metricMatrix_inv_wirtingerBar (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (l : Fin n) :
    wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹) z (Pi.single l 1) =
      -((metricMatrix w e z)⁻¹ * (chernSymbol w e z l)ᴴ) := by
  rw [chernSymbol, conjTranspose_mul, ← metricMatrix_wirtingerBar w e hz,
    (metricMatrix_posDef hw e hz).inv.isHermitian.eq, ← Matrix.mul_assoc]
  unfold wirtingerBar
  erw [metricMatrix_inv_fderiv hw e hz, metricMatrix_inv_fderiv hw e hz]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add, smul_neg]
  abel

/-- The derivative of the scalar trace is obtained by tracing ∇⁰G. -/
theorem wirtinger_relative_trace (h₀ : IsKahler w₀) (_hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (k : Fin n) :
    wirtinger (fun y ↦ ((metricMatrix w₀ e y)⁻¹ * metricMatrix w e y).trace) z (Pi.single k 1) =
      ((metricMatrix w₀ e z)⁻¹ * relativeMetricDerivative w₀ w e z k).trace := by
  have hi := metricMatrix_inv_differentiableAt h₀ e hz
  have hg := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  rw [wirtinger_trace (differentiableAt_matrix_mul hi hg), wirtinger_matrix_mul hi hg,
    metricMatrix_inv_wirtinger h₀ e hz, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    relativeMetricDerivative, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc,
    Matrix.trace_mul_comm (chernSymbol w₀ e z k), Matrix.mul_assoc]
  abel

private theorem relativeMetricDerivative_differentiableAt (h₀ : IsKahler w₀)
    (w : ↥(closedForms n X)) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (k : Fin n) :
    DifferentiableAt ℝ (fun y ↦ relativeMetricDerivative w₀ w e y k) z := by
  have hg := metricMatrix_smooth w e hz
  exact (differentiableAt_wirtinger (hg.of_le (by simp)) (Pi.single k 1)).sub
    (differentiableAt_matrix_mul (hg.differentiableAt (by simp))
      (chernSymbol_differentiableAt h₀ e hz k))

/-- Differentiate ∂G − GΓ⁰. The two curvature terms retain opposite signs. -/
theorem wirtingerBar_relativeMetricDerivative (h₀ : IsKahler w₀) (hw : IsKahler w)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (k l : Fin n) :
    wirtingerBar (fun y ↦ relativeMetricDerivative w₀ w e y k) z (Pi.single l 1) =
      wirtingerBar (metricMatrix w e) z (Pi.single l 1) * (metricMatrix w e z)⁻¹ *
        relativeMetricDerivative w₀ w e z k - loweredCurvature w e z k l +
      metricMatrix w e z * (metricMatrix w₀ e z)⁻¹ * loweredCurvature w₀ e z k l := by
  have hg := metricMatrix_smooth w e hz
  have hG := hg.differentiableAt (by simp)
  have hΓ := chernSymbol_differentiableAt h₀ e hz k
  have hD := differentiableAt_wirtinger (hg.of_le (by simp)) (Pi.single k 1)
  have hI := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e hz).det_pos.ne'
  have hI₀ := isUnit_iff_ne_zero.mpr (metricMatrix_posDef h₀ e hz).det_pos.ne'
  unfold relativeMetricDerivative
  rw [wirtingerBar_matrix_sub hD (differentiableAt_matrix_mul hG hΓ),
    wirtingerBar_matrix_mul hG hΓ, loweredCurvature_product hw e hz,
    loweredCurvature, Matrix.mul_assoc (metricMatrix w e z),
    Matrix.nonsing_inv_mul_cancel_left _ _ hI₀, chernCurvature, Matrix.mul_neg,
    Matrix.mul_assoc, Matrix.mul_sub (metricMatrix w e z)⁻¹,
    Matrix.nonsing_inv_mul_cancel_left _ _ hI, Matrix.mul_sub, ← chernSymbol]
  abel

private theorem relativeMetricDerivative_adjoint_inv (hw : IsKahler w)
    (w₀ : ↥(closedForms n X)) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (l : Fin n) :
    (relativeMetricDerivative w₀ w e z l)ᴴ * (metricMatrix w e z)⁻¹ =
      wirtingerBar (metricMatrix w e) z (Pi.single l 1) * (metricMatrix w e z)⁻¹ -
        (chernSymbol w₀ e z l)ᴴ := by
  have hI := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e hz).det_pos.ne'
  rw [relativeMetricDerivative, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul,
    (metricMatrix_isHermitian w e hz).eq, Matrix.mul_nonsing_inv_cancel_right _ _ hI,
    metricMatrix_wirtingerBar w e hz]

/-- Mixed Wirtinger derivative of tr(H⁻¹G) in arbitrary coordinates. -/
theorem wirtingerBar_wirtinger_relative_trace (h₀ : IsKahler w₀) (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (k l : Fin n) :
    wirtingerBar (fun y ↦ wirtinger
      (fun u ↦ ((metricMatrix w₀ e u)⁻¹ * metricMatrix w e u).trace) y (Pi.single k 1))
      z (Pi.single l 1) =
      ((metricMatrix w₀ e z)⁻¹ * ((relativeMetricDerivative w₀ w e z l)ᴴ *
        (metricMatrix w e z)⁻¹ * relativeMetricDerivative w₀ w e z k)).trace -
      ((metricMatrix w₀ e z)⁻¹ * loweredCurvature w e z k l).trace +
      ((metricMatrix w₀ e z)⁻¹ * metricMatrix w e z * (metricMatrix w₀ e z)⁻¹ *
        loweredCurvature w₀ e z k l).trace := by
  have he : (fun y ↦ wirtinger
      (fun u ↦ ((metricMatrix w₀ e u)⁻¹ * metricMatrix w e u).trace) y (Pi.single k 1)) =ᶠ[𝓝 z]
      (fun y ↦ ((metricMatrix w₀ e y)⁻¹ * relativeMetricDerivative w₀ w e y k).trace) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ wirtinger_relative_trace h₀ hw e hy k
  have hi := metricMatrix_inv_differentiableAt h₀ e hz
  have ha := relativeMetricDerivative_differentiableAt h₀ w e hz k
  rw [wirtingerBar_congr he, wirtingerBar_trace (differentiableAt_matrix_mul hi ha),
    wirtingerBar_matrix_mul hi ha, metricMatrix_inv_wirtingerBar h₀ e hz,
    wirtingerBar_relativeMetricDerivative h₀ hw e hz,
    relativeMetricDerivative_adjoint_inv hw w₀ e hz l]
  simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
  abel

end KAWA
