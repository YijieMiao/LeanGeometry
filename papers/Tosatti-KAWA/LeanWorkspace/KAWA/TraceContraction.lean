module

public import LeanWorkspace.KAWA.LoweredCurvature
public import LeanWorkspace.KAWA.ChernSymmetry
public import LeanWorkspace.KAWA.MetricConjugate

/-! # Kähler symmetry and the cancellation of the Ricci term in (3.23) -/

public section
namespace KAWA
open Matrix
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X] in
theorem metricMatrix_antiholomorphic_symm (b : ↥(closedForms n X))
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (i j l : Fin n) :
    wirtingerBar (fun y ↦ metricMatrix b e y j i) z (Pi.single l 1) =
    wirtingerBar (fun y ↦ metricMatrix b e y l i) z (Pi.single j 1) := by
  have hd := (metricMatrix_smooth b e hz).differentiableAt (by simp)
  rw [wirtingerBar_apply hd, wirtingerBar_apply hd, metricMatrix_wirtingerBar b e hz,
    metricMatrix_wirtingerBar b e hz, conjTranspose_apply, conjTranspose_apply,
    metricMatrix_wirtinger_symm b e hz l j i]

/-- Symmetry in the two antiholomorphic slots of the lowered tensor. -/
theorem loweredCurvature_bar_symm (hb : IsKahler b) (e : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (i j k l : Fin n) :
    loweredCurvature b e z k l j i = loweredCurvature b e z k j l i := by
  have he : (fun y ↦ wirtingerBar (fun p ↦ metricMatrix b e p j i) y (Pi.single l 1))
      =ᶠ[𝓝 z] (fun y ↦ wirtingerBar (fun p ↦ metricMatrix b e p l i) y (Pi.single j 1)) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦
      metricMatrix_antiholomorphic_symm b e hy i j l
  rw [loweredCurvature_formula hb e hz, loweredCurvature_formula hb e hz]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold wirtinger
    rw [he.fderiv_eq (𝕜 := ℝ)]
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [metricMatrix_antiholomorphic_symm b e hz p j l]

/-- Pair interchange follows from closedness and reality. -/
theorem loweredCurvature_pair (hb : IsKahler b) (e : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (i j k l : Fin n) :
    loweredCurvature b e z k l j i = loweredCurvature b e z i j l k :=
  (loweredCurvature_symm hb e hz i j k l).trans (loweredCurvature_bar_symm hb e hz k j i l)

theorem ricciForm_matrix_contracted (hb : IsKahler b) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (∑ k, ∑ l, (metricMatrix b e z)⁻¹ k l • loweredCurvature b e z k l) =
      metricMatrix (ricciForm b hb) e z := by
  rw [ricciForm_matrix hb e hz]
  refine Matrix.ext fun j i ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ricciTensor_contraction b e z i j]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    congrArg (_ * ·) (loweredCurvature_pair hb e hz i j k l)

theorem contraction_trace_ricci (h₀ : IsKahler w₀) (hb : IsKahler b) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (∑ k, ∑ l, (metricMatrix b e z)⁻¹ k l *
      ((metricMatrix w₀ e z)⁻¹ * loweredCurvature b e z k l).trace) =
    (metricTrace h₀ (ricciForm b hb) (e.val.symm z) : ℂ) := by
  rw [metricTrace_apply h₀ _ e hz, ← ricciForm_matrix_contracted hb e hz]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

end KAWA
