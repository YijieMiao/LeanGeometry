module

public import LeanWorkspace.KAWA.HilbertSchmidt
import Mathlib.Tactic.Positivity

/-! # Tosatti, KAWA, Lemma 5.18, p. 63 (arXiv v5) -/

public section

namespace KAWA

open scoped ComplexOrder Matrix.Norms.Frobenius

/-- The constant in the Hilbert–Schmidt estimate is uniform in both A and ε. -/
theorem hilbertSchmidt_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      A.trace ≤ (↑((n : ℝ) + ε) : ℂ) → (↑((1 : ℝ) - ε) : ℂ) ≤ A.det →
      ‖A - 1‖ ^ 2 ≤ C * ε := by
  exact ⟨(2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 1), by positivity, frobenius_sub_one_sq_le⟩

end KAWA
