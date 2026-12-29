module

public import ETraceSystem
public import Mathlib.Analysis.Matrix.Order

/-! # Positive real elliptic symbols in adapted directions -/

public section
noncomputable section
namespace KAWA.Elliptic
open Set Filter MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5

variable {n l : ℕ} {α ε lam : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)
variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
  {Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) → ℝ}

open Matrix
open scoped MatrixOrder
local notation "D₁" => (E →L[ℝ] ℝ)
local notation "D₂" => (E →L[ℝ] D₁)

/-- A positive definite real symbol is a sum over real directions
which separate all covectors. -/
theorem symbol_frame {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ a : Fin n → E, (∀ ℓ : D₁, (∀ i, ℓ (a i) = 0) → ℓ = 0) ∧
    ∀ H : D₂, (∑ i, ∑ j, A i j * H (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)) = ∑ k, H (a k) (a k) := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hu : IsUnit R := isUnit_of_mul_isUnit_right (hR ▸ hA.isUnit : IsUnit (star R * R))
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let a := fun k ↦ ∑ i, R k i • b i
  refine ⟨a,?_,?_⟩
  · intro ℓ h
    have hzero : R *ᵥ (fun i ↦ ℓ (b i)) = R *ᵥ (0 : Fin n → ℝ) := by
      rw [mulVec_zero]
      funext i
      simpa only [a,map_sum,map_smul,smul_eq_mul,mulVec,dotProduct,Pi.zero_apply] using h i
    have hz := mulVec_injective_iff_isUnit.mpr hu hzero
    ext1 x
    have hb : ∀ i, ℓ (b i) = 0 := fun i ↦ congrFun hz i
    rw [← b.sum_repr x]
    simp only [map_sum,map_smul,hb,smul_zero,Finset.sum_const_zero,zero_apply]
  intro H
  have he (i j : Fin n) : A i j = ∑ k, R k i * R k j := by
    rw [hR]
    simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  change (∑ i, ∑ j, A i j * H (b i) (b j)) = _
  simp only [he,Finset.sum_mul,a,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, R k i * R k j * H (b i) (b j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring

end KAWA.Elliptic
