module

public import LeanWorkspace.KAWA.MetricTrace

/-! # Pointwise order of metrics and relative trace in Corollary 3.10 -/

public section
namespace KAWA
open Matrix Unitary Complex
open scoped ContDiff Manifold ComplexOrder MatrixOrder

variable {n : ℕ} {A G : Matrix (Fin n) (Fin n) ℂ}

private theorem le_trace_smul_one (hA : A.PosSemidef) :
    A ≤ A.trace • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let U := conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
  let d : Fin n → ℂ := RCLike.ofReal ∘ hA.isHermitian.eigenvalues
  have hd : (A.trace • (1 : Matrix (Fin n) (Fin n) ℂ) - diagonal d).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg,
      hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (f := d)
      (fun k _ ↦ RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg k)) (Finset.mem_univ i)
  have he : A.trace • (1 : Matrix (Fin n) (Fin n) ℂ) - A =
      U (A.trace • 1 - diagonal d) := by
    rw [map_sub, map_smul, map_one]
    exact congrArg (_ - ·) hA.isHermitian.spectral_theorem
  rw [← sub_nonneg, he, nonneg_iff_posSemidef]
  exact hd.mul_mul_conjTranspose_same _

/-- A positive semidefinite form is bounded by its relative trace times
any positive definite reference form. -/
theorem matrix_le_trace_mul (hG : G.PosDef) (hA : A.PosSemidef) :
    A ≤ (G⁻¹ * A).trace • G := by
  obtain ⟨R, hR, h⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hG.inv.isStrictlyPositive
  have hId : star R * G * R = 1 := by
    apply hR.mul_left_cancel
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h,
      Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), one_mul, mul_one]
  have hle := le_trace_smul_one (hR.posSemidef_star_left_conjugate_iff.mpr hA)
  rw [trace_mul_cycle (star R), ← h] at hle
  rw [← sub_nonneg, nonneg_iff_posSemidef, ← hR.posSemidef_star_left_conjugate_iff,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hId,
    ← nonneg_iff_posSemidef, sub_nonneg]
  exact hle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ w : ↥(closedForms n X)}

/-- The trace controls the metric in every real tangent direction.
Neither a coordinate normalization nor a nonzero vector is required. -/
theorem metric_le_trace_mul (h₀ : IsKahler w₀) (hw : IsKahler w)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) (v : Fin n → ℂ) :
    w.val e z ![v, I • v] ≤ metricTrace h₀ w (e.val.symm z) * w₀.val e z ![v, I • v] := by
  have hle := matrix_le_trace_mul (metricMatrix_posDef h₀ e hz)
    (metricMatrix_posDef hw e hz).posSemidef
  rw [← metricTrace_apply h₀ w e hz, ← sub_nonneg, nonneg_iff_posSemidef] at hle
  have h := hle.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at h
  have hr := (Complex.le_def.mp h).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  rw [metricMatrix_eval w e hz, metricMatrix_eval w₀ e hz,
    Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_im, mul_left_comm _ 2]
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

end KAWA
