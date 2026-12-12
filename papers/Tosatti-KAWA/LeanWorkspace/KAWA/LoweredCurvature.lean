module

public import LeanWorkspace.KAWA.RicciContraction
import Mathlib.Tactic.Abel

/-! # The component formula for the lowered Chern curvature in KAWA §2.2 -/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise ComplexOrder
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

local notation "Mat(" m ")" => Matrix (Fin m) (Fin m) ℂ

theorem wirtingerBar_matrix_mul {f g : V(n) → Mat(n)} {z : V(n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V(n)) :
    wirtingerBar (fun y ↦ f y * g y) z v =
      wirtingerBar f z v * g z + f z * wirtingerBar g z v := by
  unfold wirtingerBar
  erw [fderiv_matrix_mul_apply hf hg v, fderiv_matrix_mul_apply hf hg (I • v)]
  simp only [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, smul_add]
  exact add_add_add_comm _ _ _ _

theorem wirtingerBar_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] {f g : V(n) → F} {z : V(n)} (h : f =ᶠ[𝓝 z] g) (v : V(n)) :
    wirtingerBar f z v = wirtingerBar g z v := by
  rw [wirtingerBar, wirtingerBar, h.fderiv_eq (𝕜 := ℝ)]

theorem metricMatrix_mixed_entry (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j : Fin n) (u v : V(n)) :
    wirtingerBar (fun y ↦ wirtinger (metricMatrix w e) y v) z u j i =
      wirtinger (fun y ↦ wirtingerBar (fun p ↦ metricMatrix w e p j i) y u) z v := by
  have hd := (metricMatrix_smooth w e hz).of_le (m := 2) (by simp)
  rw [← wirtingerBar_apply (differentiableAt_wirtinger hd v),
    ← wirtingerBar_wirtinger_comm ((metricMatrix_entry_smooth w e hz j i).of_le (by simp))]
  exact wirtingerBar_congr ((e.val.open_target.eventually_mem hz).mono fun _ hy ↦
    (wirtinger_apply ((metricMatrix_smooth w e hy).differentiableAt (by simp)) v j i).symm) u

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [CompactSpace X] [T2Space X]
variable {w b : ↥(closedForms n X)}

/-- Apply ∂̄ to HΓ = ∂H, using this identity on the entire chart target. -/
theorem loweredCurvature_product (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (k l : Fin n) :
    loweredCurvature w e z k l =
      -wirtingerBar (fun y ↦ wirtinger (metricMatrix w e) y (Pi.single k 1)) z (Pi.single l 1) +
      wirtingerBar (metricMatrix w e) z (Pi.single l 1) * chernSymbol w e z k := by
  have he : (fun y ↦ metricMatrix w e y * chernSymbol w e y k) =ᶠ[𝓝 z]
      (fun y ↦ wirtinger (metricMatrix w e) y (Pi.single k 1)) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    have hu := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e hy).det_pos.ne'
    rw [chernSymbol, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [← wirtingerBar_congr he, wirtingerBar_matrix_mul
    ((metricMatrix_smooth w e hz).differentiableAt (by simp)) (chernSymbol_differentiableAt hw e hz k),
    loweredCurvature, chernCurvature, Matrix.mul_neg]
  abel

theorem loweredCurvature_formula (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (i j k l : Fin n) :
    loweredCurvature w e z k l j i =
      -wirtinger (fun y ↦ wirtingerBar (fun p ↦ metricMatrix w e p j i) y (Pi.single l 1))
        z (Pi.single k 1) +
      ∑ p, ∑ q, (metricMatrix w e z)⁻¹ p q *
        wirtinger (fun y ↦ metricMatrix w e y q i) z (Pi.single k 1) *
        wirtingerBar (fun y ↦ metricMatrix w e y j p) z (Pi.single l 1) := by
  have hd := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  rw [loweredCurvature_product hw e hz, Matrix.add_apply, Matrix.neg_apply,
    metricMatrix_mixed_entry w e hz, Matrix.mul_apply]
  apply congrArg (fun t : ℂ ↦ -wirtinger (fun y ↦ wirtingerBar (fun p ↦ metricMatrix w e p j i) y (Pi.single l 1)) z (Pi.single k 1) + t)
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [chernSymbol_coordinates w e hz, mul_comm, Finset.sum_mul, wirtingerBar_apply hd]

end KAWA
