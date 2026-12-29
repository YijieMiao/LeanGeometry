module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Local and gradient regularity for the squared constraint -/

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

example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hu : isLocallyHolderCkAlpha 1 α u U) {x : E} (hx : x ∈ U) (hz : fderiv ℝ u x = 0)
    {F : P → ℝ} (hF : ContDiff ℝ ∞ F) (he : ∀ y ∈ U, F (fderiv ℝ u y) = 0)
    (B : P →L[ℝ] P →L[ℝ] ℝ) (hb' : ∀ A C, B A C = B C A)
    (hp : ∀ A : P, A ≠ 0 → 0 < (fderiv ℝ F 0 A)^2 + B A A)
    (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ y in U, B (fderiv ℝ u y) (fderiv ℝ ζ y)) = -(∫ y in U, ⟪ζ y,g⟫_ℝ)) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ u V :=
  smooth_of_constraint hn ha hb ho hu hx hz hF he B hb' hp g hw

example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hu : isLocallyHolderCkAlpha 1 α u U) {x : E} (hx : x ∈ U) (hz : fderiv ℝ u x = 0)
    {F : P → ℝ} (hF : ContDiff ℝ ∞ F) (he : ∀ y ∈ U, F (fderiv ℝ u y) = 0)
    (B : P →L[ℝ] P →L[ℝ] ℝ) (hb' : ∀ A C, B A C = B C A)
    (hp : ∀ A : P, A ≠ 0 → 0 < (fderiv ℝ F 0 A)^2 + B A A)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ y in U, B (fderiv ℝ u y) (fderiv ℝ ζ y)) = 0) :
    ContDiffAt ℝ ∞ (fderiv ℝ u) x := by
  obtain ⟨_,hv,_,_,ht⟩ := smooth_of_constraint hn ha hb ho hu hx hz hF he B hb' hp 0
    (fun ζ hd hc hs ↦ by simpa using hw ζ hd hc hs)
  exact (ht.contDiffAt hv).fderiv_right (by simp)

assert_no_sorry smooth_of_constraint
#print axioms smooth_of_constraint

end KAWA.Elliptic
