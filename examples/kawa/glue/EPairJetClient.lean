module

import EPairJet
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EPairJet -/

noncomputable section
namespace KAWA.CT
open Filter Set Function
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
variable {n : ℕ}
local notation "Q" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable {A B : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ} {u v : (Fin n → ℂ) → WithBot ℝ}

example {χ : ℝ → ℝ} {k : ℝ} {M : WithBot ℝ → WithBot ℝ → WithBot ℝ}
    (hs : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ deriv χ x) (ho : ∀ x, deriv χ x ≤ 1)
    (hc : ∀ x, 0 ≤ deriv (deriv χ) x)
    (hp₀ : ∀ a b, M a b = ⊥ ↔ a = ⊥ ∧ b = ⊥)
    (hfin : ∀ a b : ℝ, M a b = ↑(a + χ (b - a)))
    (hl : ∀ (a : ℝ) (b : WithBot ℝ), b ≤ ↑a → M a b = ↑a)
    (hr : ∀ (a : WithBot ℝ) (b : ℝ), a ≤ ↑(b-1) → M a b = ↑(b + k))
    (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (hf : u z ≠ ⊥ → ChartLower A B z (fun y ↦ (u y).unbotD 0))
    (hg : v z ≠ ⊥ → ChartLower A B z (fun y ↦ (v y).unbotD 0))
    (hz : M (u z) (v z) ≠ ⊥) :
    ChartLower A B z (fun y ↦ (M (u y) (v y)).unbotD 0) :=
  pair_jet hs hn ho hc hp₀ hfin hl hr hu hv hf hg hz

assert_no_sorry KAWA.CT.pair_jet
#print axioms KAWA.CT.pair_jet
assert_no_sorry KAWA.CT.ChartLower
#print axioms KAWA.CT.ChartLower

end KAWA.CT
