module

public import LeanWorkspace.KAWA.RicciContraction
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity

/-!
# Full curvature norm and scalar curvature in KAWA §§2.2, 4.2

We flatten the four-index covariant curvature tensor with barred indices
on the rows. Two inverse metrics act on each side in the Hilbert–Schmidt
contraction. The formula agrees with the sum of squared components in every
unitary frame, including when the dimension is zero.
-/

public section
namespace KAWA
open Matrix
open scoped Manifold ContDiff Kronecker Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

/-- A square matrix of column vectors is a metric orthonormal frame
exactly when its Gram factorization gives the inverse metric. -/
theorem metric_frame_iff {G B : M} (hG : G.PosDef) : Bᴴ * G * B = 1 ↔ B * Bᴴ = G⁻¹ := by
  rw [mul_eq_one_comm, ← Matrix.mul_assoc]
  exact ⟨fun h ↦ (Matrix.inv_eq_left_inv h).symm,
    fun h ↦ h ▸ Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')⟩

theorem exists_metric_frame {G : M} (hG : G.PosDef) : ∃ B : M, Bᴴ * G * B = 1 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hG.inv.posSemidef)
  exact ⟨B, (metric_frame_iff hG).mpr hB.symm⟩

private theorem frame_product {G B : M} (hG : G.PosDef) (hB : Bᴴ * G * B = 1) :
    (B ⊗ₖ B) * (B ⊗ₖ B)ᴴ = G⁻¹ ⊗ₖ G⁻¹ := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (metric_frame_iff hG).mp hB]

private theorem frobenius_sq_trace (A : P) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = (A * Aᴴ).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private theorem frame_norm (R B : P) :
    Real.sqrt ((B * Bᴴ * R * (B * Bᴴ) * Rᴴ).trace.re) = ‖Bᴴ * R * B‖ := by
  have h := frobenius_sq_trace (Bᴴ * R * B)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle] at h
  simp only [Matrix.mul_assoc] at h ⊢
  rw [← h, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Rows are the two antiholomorphic indices and columns the holomorphic ones. -/
@[expose] noncomputable def curvatureComponents (w : ↥(closedForms n X))
    (e : Chart n X) (z : Fin n → ℂ) : P :=
  Matrix.of fun jl ik ↦ loweredCurvature w e z ik.2 jl.2 jl.1 ik.1

/-- The Hilbert–Schmidt contraction with the inverse metric on all four indices. -/
@[expose] noncomputable def curvatureNorm (w : ↥(closedForms n X))
    (e : Chart n X) (z : Fin n → ℂ) : ℝ :=
  let H := (metricMatrix w e z)⁻¹ ⊗ₖ (metricMatrix w e z)⁻¹
  let R := curvatureComponents w e z
  Real.sqrt ((H * R * H * Rᴴ).trace.re)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)}

theorem curvatureNorm_eq_frobenius (hw : IsKahler w) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) {B : M} (hB : Bᴴ * metricMatrix w e z * B = 1) :
    curvatureNorm w e z = ‖(B ⊗ₖ B)ᴴ * curvatureComponents w e z * (B ⊗ₖ B)‖ := by
  unfold curvatureNorm
  rw [← frame_product (metricMatrix_posDef hw e hz) hB]
  exact frame_norm _ _

theorem curvatureNorm_sq_eq_sum (hw : IsKahler w) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) {B : M} (hB : Bᴴ * metricMatrix w e z * B = 1) :
    (curvatureNorm w e z)^2 =
      ∑ j, ∑ l, ∑ i, ∑ k, ‖((B ⊗ₖ B)ᴴ * curvatureComponents w e z * (B ⊗ₖ B)) (j,l) (i,k)‖^2 := by
  rw [curvatureNorm_eq_frobenius hw e hz hB, frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Fintype.sum_prod_type]

theorem scalarCurvature_eq_frame_trace (hw : IsKahler w) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) {B : M} (hB : Bᴴ * metricMatrix w e z * B = 1) :
    (scalarCurvature w hw (e.val.symm z) : ℂ) =
      ((B ⊗ₖ B)ᴴ * curvatureComponents w e z * (B ⊗ₖ B)).trace := by
  rw [scalarCurvature_coordinates hw e hz, Matrix.trace_mul_cycle,
    frame_product (metricMatrix_posDef hw e hz) hB]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, curvatureComponents, Matrix.of_apply, ricciTensor_contraction,
    Finset.mul_sum, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm]

private theorem trace_abs_le (A : P) : ‖A.trace‖ ≤ (n : ℝ)^2 * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ ↦ Matrix.norm_apply_le_frobenius_norm A i i)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, sq]

/-- A dimension-only bound sufficient for the implication from tensor
bounds to scalar bounds in Proposition 4.7. -/
theorem scalarCurvature_abs_le_curvatureNorm (hw : IsKahler w) (e : Chart n X)
    {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    |scalarCurvature w hw (e.val.symm z)| ≤ (n : ℝ)^2 * curvatureNorm w e z := by
  obtain ⟨B,hB⟩ := exists_metric_frame (metricMatrix_posDef hw e hz)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, scalarCurvature_eq_frame_trace hw e hz hB,
    curvatureNorm_eq_frobenius hw e hz hB]
  exact trace_abs_le _

/-- The metric Hilbert–Schmidt contraction is invariant under a simultaneous
change of basis of the metric and the covariant four-tensor. -/
theorem curvatureNorm_eq_of_transform (hw : IsKahler w) (e f : Chart n X)
    {z y : Fin n → ℂ} (hz : z ∈ e.val.target) (hy : y ∈ f.val.target)
    {A : M} (hG : metricMatrix w e z = Aᴴ * metricMatrix w f y * A)
    (hR : curvatureComponents w e z =
      (A ⊗ₖ A)ᴴ * curvatureComponents w f y * (A ⊗ₖ A)) :
    curvatureNorm w e z = curvatureNorm w f y := by
  obtain ⟨B,hB⟩ := exists_metric_frame (metricMatrix_posDef hw e hz)
  have hAB : (A * B)ᴴ * metricMatrix w f y * (A * B) = 1 := by
    rw [hG] at hB
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hB
  rw [curvatureNorm_eq_frobenius hw e hz hB, curvatureNorm_eq_frobenius hw f hy hAB,
    hR, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end KAWA
