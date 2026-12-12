module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# KAWA pp. 21–22. Completing the square in the logarithmic trace calculation

The stored matrices have antiholomorphic rows. Thus A k q i represents
the component ∇⁰ₖ gᵢq̄. The algebra is valid in an arbitrary frame. Matching
A and its contraction with the derivatives of the flowing metric and of
the trace is a separate geometric step.
-/

public section
namespace KAWA
open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
variable {G₀ G : Matrix (Fin n) (Fin n) ℂ}

/-- The contraction of a three-index array with its conjugate. -/
@[expose] noncomputable def traceTensorSquare (G₀ G : Mat) (A : Fin n → Mat) : ℂ :=
  ∑ k, ∑ l, G⁻¹ k l * (G₀⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace

/-- The six original indices and the three inverse-metric weights. -/
theorem traceTensorSquare_indices (G₀ G : Mat) (A : Fin n → Mat) :
    traceTensorSquare G₀ G A =
      ∑ k, ∑ l, ∑ i, ∑ j, ∑ q, ∑ p, G₀⁻¹ i j * G⁻¹ k l * G⁻¹ p q *
        A k q i * star (A l p j) := by
  simp only [traceTensorSquare, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private theorem inv_factor (hG : G.PosDef) : ∃ R : Mat, IsUnit R ∧ G⁻¹ = R * star R :=
  CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hG.inv.isStrictlyPositive

private theorem trace_pair_nonneg (h₀ : G₀.PosDef) (hG : G.PosDef) (U : Mat) :
    0 ≤ (G₀⁻¹ * (Uᴴ * G⁻¹ * U)).trace := by
  obtain ⟨R, _, he⟩ := inv_factor h₀
  have h := ((hG.inv.posSemidef.conjTranspose_mul_mul_same U).conjTranspose_mul_mul_same
    R).trace_nonneg
  rw [trace_mul_cycle, ← star_eq_conjTranspose, ← he] at h
  exact h

private theorem trace_pair_sum (G₀ G : Mat) (A : Fin n → Mat) (r : Fin n → ℂ) :
    let Y := ∑ k, r k • A k
    (G₀⁻¹ * (Yᴴ * G⁻¹ * Y)).trace =
      ∑ k, ∑ l, (r k * star (r l)) * (G₀⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace := by
  intro Y
  unfold Y
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc (r k)]

/-- Positivity follows by factoring the k,l weight and grouping all
columns of its square root. No simultaneous diagonalization is required. -/
theorem traceTensorSquare_nonneg (h₀ : G₀.PosDef) (hG : G.PosDef) (A : Fin n → Mat) :
    0 ≤ traceTensorSquare G₀ G A := by
  obtain ⟨R, _, he⟩ := inv_factor hG
  have h (k l : Fin n) : (G⁻¹) k l = ∑ j, R k j * star (R l j) := by
    rw [he, star_eq_conjTranspose, Matrix.mul_apply]
    rfl
  unfold traceTensorSquare
  simp only [h, Finset.sum_mul]
  rw [show (∑ k, ∑ l, ∑ j, R k j * star (R l j) * (G₀⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace) =
      ∑ j, ∑ k, ∑ l, R k j * star (R l j) * (G₀⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace by
    rw [Finset.sum_comm (f := fun j k ↦ ∑ l,
      R k j * star (R l j) * (G₀⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← trace_pair_sum G₀ G A (fun k ↦ R k j)]
  exact trace_pair_nonneg h₀ hG _

private theorem relative_trace_pos [NeZero n] (h₀ : G₀.PosDef) (hG : G.PosDef) :
    0 < (G₀⁻¹ * G).trace := by
  obtain ⟨R, hR, he⟩ := inv_factor h₀
  have h := (hR.posDef_star_left_conjugate_iff.mpr hG).trace_pos
  rwa [trace_mul_cycle, ← he] at h

/-- Cross term for a fixed pair k,l, with the k-direction trace coefficient c. -/
theorem trace_square_cross (h₀ : G₀.PosDef) (hG : G.PosDef) (Y : Mat) (c : ℂ) :
    (G₀⁻¹ * (Yᴴ * G⁻¹ * (c • G))).trace = c * star (G₀⁻¹ * Y).trace := by
  rw [Matrix.mul_smul, Matrix.nonsing_inv_mul_cancel_right G Yᴴ
      (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.mul_smul, trace_smul, smul_eq_mul,
    ← trace_conjTranspose, conjTranspose_mul, h₀.inv.isHermitian.eq, trace_mul_comm]

variable [NeZero n]

private theorem trace_pair_project (h₀ : G₀.PosDef) (hG : G.PosDef) (U Y : Mat) (r : ℂ) :
    let c := (G₀⁻¹ * U).trace / (G₀⁻¹ * G).trace
    (G₀⁻¹ * ((Y - r • G)ᴴ * G⁻¹ * (U - c • G))).trace =
      (G₀⁻¹ * (Yᴴ * G⁻¹ * U)).trace - c * star (G₀⁻¹ * Y).trace := by
  intro c
  have hz : (G₀⁻¹ * (U - c • G)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (relative_trace_pos h₀ hG).ne').symm
  rw [conjTranspose_sub, conjTranspose_smul, hG.isHermitian.eq, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub G₀⁻¹, trace_sub, Matrix.mul_smul,
    trace_smul, hz, smul_zero, sub_zero, Matrix.mul_sub, Matrix.mul_sub, trace_sub,
    trace_square_cross h₀ hG]

/-- Exact square identity with no diagonal or frame restriction. -/
theorem trace_square_identity (h₀ : G₀.PosDef) (hG : G.PosDef) (A : Fin n → Mat) :
    let D := fun k ↦ (G₀⁻¹ * A k).trace
    let S := (G₀⁻¹ * G).trace
    traceTensorSquare G₀ G (fun k ↦ A k - (D k / S) • G) =
      traceTensorSquare G₀ G A - (∑ k, ∑ l, G⁻¹ k l * D k * star (D l)) / S := by
  intro D S
  unfold traceTensorSquare D S
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [trace_pair_project h₀ hG (A k) (A l)]
  ring

/-- The bracket in the differential inequality for log S is nonnegative. -/
theorem trace_square_nonneg (h₀ : G₀.PosDef) (hG : G.PosDef) (A : Fin n → Mat) :
    0 ≤ traceTensorSquare G₀ G A -
      (∑ k, ∑ l, G⁻¹ k l * (G₀⁻¹ * A k).trace * star (G₀⁻¹ * A l).trace) /
        (G₀⁻¹ * G).trace := by
  rw [← trace_square_identity h₀ hG A]
  exact traceTensorSquare_nonneg h₀ hG _

end KAWA
