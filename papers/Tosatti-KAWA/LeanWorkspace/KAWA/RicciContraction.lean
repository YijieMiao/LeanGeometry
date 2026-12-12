module

public import LeanWorkspace.KAWA.ChernCurvature
public import LeanWorkspace.KAWA.MetricLogDerivative

/-!
# KAWA §2.2. From the Chern contraction to the global Ricci form

Trace the connection matrix using Jacobi's formula and differentiate the
result on the open target of the chart. This identifies the curvature of
the Chern connection with the global form constructed from volume densities.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise ComplexOrder
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

local notation "Mat(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [CompactSpace X] [T2Space X]
variable {w b : ↥(closedForms n X)}

theorem chernSymbol_differentiableAt (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ chernSymbol w e y i) z :=
  differentiableAt_matrix_mul (metricMatrix_inv_differentiableAt hw e hz)
    (differentiableAt_wirtinger ((metricMatrix_smooth w e hz).of_le (by simp)) _)

theorem chernCurvature_coordinates (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j k l : Fin n) :
    chernCurvature w e z k l j i =
      -wirtingerBar (fun y ↦ chernSymbol w e y k j i) z (Pi.single l 1) := by
  rw [wirtingerBar_apply (chernSymbol_differentiableAt hw e hz k)]
  rfl

theorem chernSymbol_trace (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i : Fin n) :
    (chernSymbol w e z i).trace =
      wirtinger (fun p ↦ (Real.log (metricMatrix w e p).det.re : ℂ)) z (Pi.single i 1) := by
  rw [wirtinger_eq_ofReal ((metricMatrix_log_det_smooth hw e hz).differentiableAt (by simp)),
    metricMatrix_log_det_fderiv hw e hz, metricMatrix_log_det_fderiv hw e hz,
    chernSymbol, wirtinger, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul]
  rfl

theorem ricciTensor_levi (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j : Fin n) :
    ricciTensor w e z j i =
      -leviMatrix (fderiv ℝ (fderiv ℝ (fun p ↦ Real.log (metricMatrix w e p).det.re)) z) j i := by
  have he : (fun y ↦ (chernSymbol w e y i).trace) =ᶠ[𝓝 z]
      (fun y ↦ wirtinger (fun p ↦ (Real.log (metricMatrix w e p).det.re : ℂ))
        y (Pi.single i 1)) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ chernSymbol_trace hw e hy i
  rw [ricciTensor_trace hw e hz, ← wirtingerBar_trace (chernSymbol_differentiableAt hw e hz i),
    leviMatrix_eq_wirtingerBar_wirtinger ((metricMatrix_log_det_smooth hw e hz).of_le (by simp))]
  unfold wirtingerBar
  rw [he.fderiv_eq (𝕜 := ℝ)]

/-- The order of derivatives and the two negative signs match the printed
curvature definition and Ricci formula, respectively. -/
theorem ricciTensor_log_det (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j : Fin n) :
    ricciTensor w e z j i =
      -wirtinger (fun y ↦ wirtingerBar
        (fun p ↦ (Real.log (metricMatrix w e p).det.re : ℂ)) y (Pi.single j 1))
        z (Pi.single i 1) := by
  rw [ricciTensor_levi hw e hz,
    leviMatrix_eq_wirtinger_wirtingerBar ((metricMatrix_log_det_smooth hw e hz).of_le (by simp))]

theorem ricciForm_matrix (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    metricMatrix (ricciForm w hw) e z = ricciTensor w e z := by
  rw [ricciForm_matrix_levi hw e hz]
  exact Matrix.ext fun j i ↦ (ricciTensor_levi hw e hz i j).symm

/-- The actual real alternating two-form equals the printed wedge formula. -/
theorem ricciForm_curvature_eval (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (u v : V(n)) :
    ((ricciForm w hw).val e z ![u,v] : ℂ) =
      I * (∑ i, ∑ j, ricciTensor w e z j i * (u i * star (v j) - v i * star (u j))) := by
  rw [← ricciForm_matrix hw e hz]
  exact (metricMatrix_printed (ricciForm w hw) e hz).2 u v

/-- Smooth real scalar curvature of the Kähler metric. -/
@[expose] noncomputable def scalarCurvature (w : ↥(closedForms n X)) (hw : IsKahler w) :
    C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ :=
  metricTrace hw (ricciForm w hw)

theorem scalarCurvature_coordinates (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (scalarCurvature w hw (e.val.symm z) : ℂ) =
      ∑ i, ∑ j, (metricMatrix w e z)⁻¹ i j * ricciTensor w e z j i := by
  rw [scalarCurvature, metricTrace_apply hw _ e hz, ricciForm_matrix hw e hz]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]

end KAWA
