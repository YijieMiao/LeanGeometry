module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Applying the local coercivity theorem to a field of gradients -/

open scoped ContDiff
namespace KAWA.Elliptic

example {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ψ : V → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hp : ∀ B : V, B ≠ 0 → 0 < fderiv ℝ (fderiv ℝ Ψ) 0 B B) :
    ∃ (lam ε : ℝ), 0 < lam ∧ 0 < ε ∧ ∀ A : V, ‖A‖ ≤ ε →
      ∀ B : V, lam * ‖B‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) A B B :=
  hessian_coercive_near_zero hΨ hp

section System
variable {n l : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin l)
local notation "P" => (E →L[ℝ] W)

example {Ψ : P → ℝ} (hs : ContDiff ℝ ∞ Ψ)
    (hp : ∀ B : P, B ≠ 0 → 0 < fderiv ℝ (fderiv ℝ Ψ) 0 B B) :
    ∃ (lam ε : ℝ), 0 < lam ∧ 0 < ε ∧
      ∀ (U : Set E) (u : E → W), (∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ ε) →
        ∀ x ∈ U, ∀ A : P,
          lam * ‖A‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x) A A := by
  obtain ⟨lam, ε, hl, he, h⟩ := hessian_coercive_near_zero hs hp
  exact ⟨lam, ε, hl, he, fun _ _ hu x hx ↦ h _ (hu x hx)⟩

example {Ψ : EuclideanSpace ℝ (Fin 0) → ℝ} (hs : ContDiff ℝ ∞ Ψ) :
    ∃ (lam ε : ℝ), 0 < lam ∧ 0 < ε ∧ ∀ A, ‖A‖ ≤ ε →
      ∀ B, lam * ‖B‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) A B B :=
  hessian_coercive_near_zero hs fun B hB ↦ (hB (Subsingleton.elim B 0)).elim

end System

assert_no_sorry KAWA.Elliptic.hessian_coercive_near_zero
#print axioms KAWA.Elliptic.hessian_coercive_near_zero

end KAWA.Elliptic
