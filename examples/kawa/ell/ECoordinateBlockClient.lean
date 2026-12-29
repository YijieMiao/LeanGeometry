module

import ECoordinateBlock
import Mathlib.Util.AssertNoSorry

/-! # Using the coordinate energy on an arbitrary finite family of directions -/

section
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

example (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    {ι : Type} [Fintype ι] (a : ι → E) (T : W →L[ℝ] ℝ) (c : E)
    (hs : ∀ x ∈ U, ∀ y, T (fderiv ℝ u x y) = ⟪x-c,y⟫_ℝ) :
    ∃ (B : P →L[ℝ] P →L[ℝ] ℝ) (g : W), (∀ A C, B A C = B C A) ∧
      (∀ A, B A A = ∑ i, (T (A (a i))) ^ 2) ∧
      ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
        (∫ x in U, B (fderiv ℝ u x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ) :=
  coordinate_block ho hu a T c hs

example (ho : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    {ι : Type} [Fintype ι] (a : ι → E) (T : W →L[ℝ] ℝ) (c : E)
    (hs : ∀ x ∈ U, ∀ y, T (fderiv ℝ u x y) = ⟪x-c,y⟫_ℝ) :
    ∃ (B : P →L[ℝ] P →L[ℝ] ℝ) (g : W), (∀ A : P, 0 ≤ B A A) ∧
      (∀ A : P, B A A = 0 ↔ ∀ i, T (A (a i)) = 0) ∧
      ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
        (∫ x in U, B (fderiv ℝ u x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ) := by
  obtain ⟨B,g,_,hd,hw⟩ := coordinate_block ho hu a T c hs
  refine ⟨B,g,fun A ↦ ?_,fun A ↦ ?_,hw⟩
  · rw [hd]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · rw [hd, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
    simp

assert_no_sorry KAWA.Elliptic.coordinate_block
#print axioms KAWA.Elliptic.coordinate_block

end KAWA.Elliptic
