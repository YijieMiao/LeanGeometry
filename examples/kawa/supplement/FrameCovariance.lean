module

public import IntrinsicOrderKahler
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Inverse Hermitian metric from an orthonormal real frame

In the convention of Tosatti's KAWA lectures, §2.3, the associated
real pairing is twice the real part of the Hermitian pairing. Combining
the real expansions of v and i v recovers the complex reconstruction
formula with coefficient one. Contracting a holomorphic and a conjugate
slot over the real frame therefore inserts the inverse Hermitian matrix.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Complex Matrix
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem real_frame_expansion (b : V →L[ℝ] V →L[ℝ] ℝ) (e : Module.Basis ι ℝ V)
    (he : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (v : V) (k : Fin n) :
    (∑ l, e l k * (b (e l) v : ℂ)) = v k := by
  have hr (l : ι) : e.repr v l = b (e l) v := by
    have h := congrArg (b (e l)) (e.sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul,he,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
    exact h
  have h := congrFun (e.sum_repr v) k
  simp only [Finset.sum_apply,Pi.smul_apply,real_smul,hr] at h
  simpa only [mul_comm] using h

private theorem reconstruct_coeff (x y : ℂ) :
    x * y = (x * ((2 * y.re : ℝ) : ℂ) - I * (x * ((2 * (I * y).re : ℝ) : ℂ))) / 2 := by
  rw [I_mul_re,ofReal_mul,ofReal_mul,ofReal_neg,ofReal_ofNat]
  calc
    _ = x * ((y.re : ℂ) + y.im * I) := by rw [re_add_im]
    _ = _ := by ring

private theorem frame_reconstruct (G : Mat) (e : Module.Basis ι ℝ V)
    (he : ∀ i j, matrixPair reCLM G (e i) (e j) = if i = j then 1 else 0)
    (v : V) (k : Fin n) :
    (∑ l, e l k * (star (e l) ⬝ᵥ (G *ᵥ v))) = v k := by
  let b := matrixPair reCLM G
  calc
    _ = ((∑ l, e l k * (b (e l) v : ℂ)) -
        I * (∑ l, e l k * (b (e l) (I • v) : ℂ))) / 2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [b,matrixPair_apply,mulVec_smul,dotProduct_smul,smul_eq_mul]
      exact reconstruct_coeff _ _
    _ = _ := by
      rw [real_frame_expansion b e he,real_frame_expansion b e he,Pi.smul_apply,smul_eq_mul,
        ← mul_assoc,I_mul_I]
      ring

/-- A real orthonormal basis for twice the real part of a complex
matrix pairing gives an entrywise formula for the complex inverse. -/
theorem matrixPair_frame_covariance (G : Mat) (e : Module.Basis ι ℝ V)
    (he : ∀ i j, matrixPair reCLM G (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin n) :
    (∑ l, e l i * conj (e l j)) = G⁻¹ i j := by
  let A : Mat := Matrix.of fun p q ↦ ∑ l, e l p * conj (e l q)
  have ha : A * G = 1 := by
    ext p q
    have h := frame_reconstruct G e he (Pi.single q 1) p
    simp only [mulVec_single_one,dotProduct,col_apply,Pi.star_apply,Complex.star_def,
      Pi.single_apply,Finset.mul_sum] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [A,Matrix.of_apply,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact h
  rw [inv_eq_left_inv ha]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- In the Kähler chart convention, contraction in an orthonormal real
frame gives the inverse metric, with the conjugate on the second leg. -/
theorem frame_covariance (g : ↥(closedForms n X)) (c : Chart n X) {z : V}
    (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (he : ∀ i j, chartMetric g c z (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin n) :
    (∑ l, e l i * conj (e l j)) = (metricMatrix g c z)⁻¹ i j :=
  matrixPair_frame_covariance (metricMatrix g c z) e he i j

end KAWA.RealChart
