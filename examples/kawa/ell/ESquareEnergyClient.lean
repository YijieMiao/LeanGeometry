module

import ESquareEnergy
import Mathlib.Util.AssertNoSorry

/-! # Realizing a coercive quadratic estimate by the Hessian of a smooth energy -/

namespace KAWA.Elliptic
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℝ}

example (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hb : ∀ x y, B x y = B y x) :
    ∃ Ψ : V → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ x, F x = 0 → fderiv ℝ Ψ x = B x) ∧
      ∀ y, fderiv ℝ (fderiv ℝ Ψ) 0 y y = (fderiv ℝ F 0 y)^2 + B y y :=
  square_energy hF h0 B hb

-- The same energy keeps the prescribed first variation on the entire
-- zero set and realizes the input lower bound in every direction.
example (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hb : ∀ x y, B x y = B y x)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y, δ * ‖y‖^2 ≤ (fderiv ℝ F 0 y)^2 + B y y) :
    ∃ Ψ : V → ℝ, ContDiff ℝ ∞ Ψ ∧ fderiv ℝ Ψ 0 = 0 ∧
      (∀ x, F x = 0 → fderiv ℝ Ψ x = B x) ∧
      (∀ y, δ * ‖y‖^2 ≤ fderiv ℝ (fderiv ℝ Ψ) 0 y y) ∧
      ∀ y : V, y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ Ψ) 0 y y := by
  obtain ⟨Ψ,hΨ,hd,hh⟩ := square_energy hF h0 B hb
  have hbound (y : V) := (h y).trans_eq (hh y).symm
  exact ⟨Ψ,hΨ,(hd 0 h0).trans (map_zero B),hd,hbound,
    fun y hy ↦ (mul_pos hδ (pow_pos (norm_pos_iff.mpr hy) 2)).trans_le (hbound y)⟩

assert_no_sorry KAWA.Elliptic.square_energy
#print axioms KAWA.Elliptic.square_energy
end KAWA.Elliptic
