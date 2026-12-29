module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Regularity for solutions with a constant source -/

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
    (hΨ : ContDiff ℝ ∞ Ψ) (hl : 0 < lam)
    (he : ∀ A : P, ‖A‖ ≤ ε → ∀ B : P, lam * ‖B‖^2 ≤ fderiv ℝ (fderiv ℝ Ψ) A B B)
    (hu : isLocallyHolderCkAlpha 1 α u U) (hbnd : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ ε)
    (g : W)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ x)) = -(∫ x in U, ⟪ζ x,g⟫_ℝ)) :
    ContDiffOn ℝ ∞ u U :=
  smooth_autonomous hn ha hb ho hΨ hl he hu hbnd g hw

-- The gradient is smooth on the same open set, with no loss near any interior point.
example (hn : 1 ≤ n) (ha : 0 < α) (hb : α < 1) (ho : IsOpen U)
    (hΨ : ContDiff ℝ ∞ Ψ) (hl : 0 < lam)
    (he : ∀ A : P, ‖A‖ ≤ ε → ∀ B : P, lam * ‖B‖^2 ≤ fderiv ℝ (fderiv ℝ Ψ) A B B)
    (hu : isLocallyHolderCkAlpha 1 α u U) (hbnd : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ ε)
    (hw : ∀ ζ : E → W, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
      (∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ x)) = 0) :
    ContDiffOn ℝ ∞ (fderiv ℝ u) U := by
  apply ContDiffOn.fderiv_of_isOpen _ ho (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)
  exact smooth_autonomous hn ha hb ho hΨ hl he hu hbnd 0
    (fun ζ hz hc hs ↦ by simpa using hw ζ hz hc hs)

assert_no_sorry smooth_of_linearized_system
#print axioms smooth_of_linearized_system
assert_no_sorry derivative_of_constant_pairing
#print axioms derivative_of_constant_pairing
assert_no_sorry linearize_autonomous
#print axioms linearize_autonomous
assert_no_sorry smooth_autonomous
#print axioms smooth_autonomous

end KAWA.Elliptic
