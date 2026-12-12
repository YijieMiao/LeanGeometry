module

public import LeanWorkspace.KAWA.Wirtinger
public import LeanWorkspace.KAWA.MetricTrace
public import LeanWorkspace.KAWA.FirstChern

/-!
# The local Chern connection and the contracted curvature of §2.2

H has entries H_{ji} = g_{i j̄}. Thus Γᵏᵢⱼ is row k, column j of
H⁻¹ ∂ᵢH. The ordinary row-column product H R lowers the upper index.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise ComplexOrder
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

local notation "Mat(" m ")" => Matrix (Fin m) (Fin m) ℂ

/-- Christoffel symbols in a holomorphic coordinate frame. -/
@[expose] noncomputable def chernSymbol (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) (i : Fin n) : Mat(n) :=
  (metricMatrix w e z)⁻¹ * wirtinger (metricMatrix w e) z (Pi.single i 1)

/-- Endomorphism curvature, with the last two direction indices fixed. -/
@[expose] noncomputable def chernCurvature (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) (k l : Fin n) : Mat(n) :=
  -wirtingerBar (fun y ↦ chernSymbol w e y k) z (Pi.single l 1)

/-- Entry (j,i) is the four-index component R_{i j̄ k l̄}. -/
@[expose] noncomputable def loweredCurvature (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) (k l : Fin n) : Mat(n) :=
  metricMatrix w e z * chernCurvature w e z k l

/-- Contract the lowered curvature. This definition uses no determinant derivatives. -/
@[expose] noncomputable def ricciTensor (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) : Mat(n) :=
  Matrix.of fun j i ↦ ((metricMatrix w e z)⁻¹ * loweredCurvature w e z i j).trace

theorem chernSymbol_coordinates (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j k : Fin n) :
    chernSymbol w e z i k j =
      ∑ l, (metricMatrix w e z)⁻¹ k l *
        wirtinger (fun y ↦ metricMatrix w e y l j) z (Pi.single i 1) := by
  simp only [chernSymbol, Matrix.mul_apply, wirtinger_apply
    ((metricMatrix_smooth w e hz).differentiableAt (by simp))]

theorem loweredCurvature_coordinates (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) (i j k l : Fin n) :
    loweredCurvature w e z k l j i =
      ∑ p, metricMatrix w e z j p * chernCurvature w e z k l p i :=
  Matrix.mul_apply

theorem ricciTensor_contraction (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V(n)) (i j : Fin n) :
    ricciTensor w e z j i = ∑ k, ∑ l,
      (metricMatrix w e z)⁻¹ k l * loweredCurvature w e z i j l k := by
  simp only [ricciTensor, of_apply, Matrix.trace, diag_apply, Matrix.mul_apply]

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [CompactSpace X] [T2Space X]
variable {w b : ↥(closedForms n X)}

theorem ricciTensor_trace (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j : Fin n) :
    ricciTensor w e z j i =
      -(wirtingerBar (fun y ↦ chernSymbol w e y i) z (Pi.single j 1)).trace := by
  have hu := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e hz).det_pos.ne'
  rw [ricciTensor, of_apply, loweredCurvature, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, chernCurvature, trace_neg]

/-- Coefficients of the global form using the local log determinant formula. -/
theorem ricciForm_matrix_levi (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    metricMatrix (ricciForm w hw) e z =
      -leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re)) z) := by
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [ricciForm_apply hw e hz, localDDC, ContinuousAlternatingMap.neg_apply,
    extDeriv_dC_eq ((metricMatrix_log_det_smooth hw e hz).of_le (by simp)),
    neg_mulVec, dotProduct_neg, dotProduct_leviMatrix,
    Complex.neg_im, mul_neg]

end KAWA
