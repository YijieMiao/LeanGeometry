module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # The augmented system has zero gradient at its center -/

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

local notation "D₁" => (E →L[ℝ] ℝ)

example (ho : IsOpen U) (ha : 0 < α) (hb : α < 1) (c : E)
    (R : W ≃L[ℝ] (D₁ × ℝ)) (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α) :
    ∃ u : E → W, isLocallyHolderCkAlpha 1 α u U ∧
      (∀ x ∈ U, ∀ v, R (fderiv ℝ u x v) =
        ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) c) v, ⟪x-c,v⟫_ℝ)) ∧
      (∀ V : Set E, V ⊆ U → IsOpen V → ContDiffOn ℝ ∞ u V → ContDiffOn ℝ ∞ f V) :=
  augment_gradient ho ha hb c R f hf hh

example (ho : IsOpen U) (ha : 0 < α) (hb : α < 1) (c : E)
    (R : W ≃L[ℝ] (D₁ × ℝ)) (f : E → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hh : ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * ‖x-y‖ ^ α) (hc : c ∈ U) :
    ∃ u : E → W, isLocallyHolderCkAlpha 1 α u U ∧ fderiv ℝ u c = 0 ∧
      ∀ V : Set E, V ⊆ U → IsOpen V → ContDiffOn ℝ ∞ u V → ContDiffOn ℝ ∞ f V := by
  obtain ⟨u,hu,hd,hs⟩ := augment_gradient ho ha hb c R f hf hh
  refine ⟨u,hu,ContinuousLinearMap.ext fun v ↦ R.injective ?_,hs⟩
  rw [hd c hc v]
  simp

assert_no_sorry KAWA.Elliptic.augment_gradient
#print axioms KAWA.Elliptic.augment_gradient

end KAWA.Elliptic
