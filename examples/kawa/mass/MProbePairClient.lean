module

import MProbePair
import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass
open scoped Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V" => (Fin n → ℂ)

assert_no_sorry KAWA.Mass.probePair
assert_no_sorry KAWA.Mass.probePair_apply
assert_no_sorry KAWA.Mass.probePair_apply_symm
assert_no_sorry KAWA.Mass.probePair_eq_zero
assert_no_sorry KAWA.Mass.probePair_I_smul

noncomputable example (e : Chart n X) (v w : V) :
    𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ] Test n X := probePair e v w

variable (e : Chart n X) (v w : Fin n → ℂ) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
  (a : ↥(closedForms n X))

example : probePair e v w = (1 / 2 : ℝ) •
    (probe e v + probe e w - probe e (v + Complex.I • w)) := rfl

example {x : X} (hx : x ∈ e.val.source) :
    probePair e v w φ a x = φ (e.val x) * a.val e (e.val x) ![v, w] :=
  probePair_apply e v w φ a hx

example {z : V} (hz : z ∈ e.val.target) :
    probePair e v w φ a (e.val.symm z) = φ z * a.val e z ![v, w] :=
  probePair_apply_symm e v w φ a hz

example {x : X} (hx : x ∉ e.val.source) :
    probePair e v w φ a x = 0 := probePair_eq_zero e v w φ a hx

example : probePair e (Complex.I • v) (Complex.I • w) = probePair e v w :=
  probePair_I_smul e v w

-- Polarization recovers the positive directional contraction.
example (hφ : ∀ z, 0 ≤ φ z) : probePair e v (Complex.I • v) φ ∈ tests n X := by
  have he : probePair e v (Complex.I • v) φ = probe e v φ := by
    refine LinearMap.ext fun b ↦ ContMDiffMap.ext fun x ↦ ?_
    by_cases hx : x ∈ e.val.source
    · rw [probePair_apply e _ _ φ b hx, probe_apply e v φ b hx]
    · rw [probePair_eq_zero e _ _ φ b hx, probe_eq_zero e v φ b hx]
  rw [he]
  exact probe_pos e v φ hφ

#print axioms KAWA.Mass.probePair
#print axioms KAWA.Mass.probePair_apply
#print axioms KAWA.Mass.probePair_apply_symm
#print axioms KAWA.Mass.probePair_eq_zero
#print axioms KAWA.Mass.probePair_I_smul
