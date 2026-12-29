module

import EGradientBlock
import EConstraint
import Mathlib.Util.AssertNoSorry

/-! # Testing the gradient correction against a constraint with trace linearization -/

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
    {ι : Type} [Fintype ι] (a : ι → E) (L : ι → W →L[ℝ] ℝ)
    (hs : ∀ x ∈ U, ∀ i j, L i (fderiv ℝ u x (a j)) = L j (fderiv ℝ u x (a i))) :
    ∃ B : P →L[ℝ] P →L[ℝ] ℝ, (∀ A C, B A C = B C A) ∧
      (∀ A, B A A = (∑ i, ∑ j, (L i (A (a j)))^2) - (∑ i, L i (A (a i)))^2) ∧
      ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
        (∫ x in U, B (fderiv ℝ u x) (fderiv ℝ ζ x)) = 0 :=
  gradient_block ho hu a L hs

-- When the chosen components separate linear maps and the constraint
-- linearizes to their trace, the correction gives strict positivity.
example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hu : isLocallyHolderCkAlpha 1 α u U) {x : E} (hx : x ∈ U) (hz : fderiv ℝ u x = 0)
    {F : P → ℝ} (hF : ContDiff ℝ ∞ F) (he : ∀ y ∈ U, F (fderiv ℝ u y) = 0)
    {ι : Type} [Fintype ι] (a : ι → E) (L : ι → W →L[ℝ] ℝ)
    (hs : ∀ y ∈ U, ∀ i j, L i (fderiv ℝ u y (a j)) = L j (fderiv ℝ u y (a i)))
    (ht : ∀ A : P, fderiv ℝ F 0 A = ∑ i, L i (A (a i)))
    (hsep : ∀ A : P, (∀ i j, L i (A (a j)) = 0) → A = 0) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨B,hsym,hdiag,hw⟩ := gradient_block ho hu.1 a L hs
  have hp (A : P) (hA : A ≠ 0) : 0 < (fderiv ℝ F 0 A)^2 + B A A := by
    rw [ht, hdiag, add_sub_cancel]
    have hnz : ¬∀ i j, L i (A (a j)) = 0 := fun h ↦ hA (hsep A h)
    push Not at hnz
    obtain ⟨i, j, h⟩ := hnz
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero h⟩
  obtain ⟨_,hv,_,_,hl⟩ := smooth_of_constraint hn ha hb ho hu hx hz hF he B hsym hp 0
    (fun ζ hd hc hζ ↦ by simpa using hw ζ hd hc hζ)
  exact hl.contDiffAt hv

assert_no_sorry KAWA.Elliptic.gradient_block
#print axioms KAWA.Elliptic.gradient_block

end KAWA.Elliptic
