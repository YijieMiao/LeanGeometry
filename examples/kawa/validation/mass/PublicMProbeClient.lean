module

import KAWAMass

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass
open scoped Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V" => (Fin n → ℂ)

assert_no_sorry KAWA.Mass.probe
assert_no_sorry KAWA.Mass.probe_apply
assert_no_sorry KAWA.Mass.probe_apply_symm
assert_no_sorry KAWA.Mass.probe_eq_zero
assert_no_sorry KAWA.Mass.probe_pos

noncomputable example (e : Chart n X) (v : V) :
    𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ] Test n X := probe e v

variable (e : Chart n X) (v : Fin n → ℂ) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
  (a : ↥(closedForms n X))

example {x : X} (hx : x ∈ e.val.source) :
    probe e v φ a x = φ (e.val x) * a.val e (e.val x) ![v, Complex.I • v] :=
  probe_apply e v φ a hx

example {z : V} (hz : z ∈ e.val.target) :
    probe e v φ a (e.val.symm z) = φ z * a.val e z ![v, Complex.I • v] :=
  probe_apply_symm e v φ a hz

example {x : X} (hx : x ∉ e.val.source) :
    probe e v φ a x = 0 := probe_eq_zero e v φ a hx

example (hφ : ∀ z, 0 ≤ φ z) : probe e v φ ∈ tests n X :=
  probe_pos e v φ hφ

-- A positive functional on the cone is positive on every local directional test.
example (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L)
    (hφ : ∀ z, 0 ≤ φ z) : 0 ≤ T.comp (probe e v) φ :=
  hT _ (probe_pos e v φ hφ)

#print axioms KAWA.Mass.probe
#print axioms KAWA.Mass.probe_apply
#print axioms KAWA.Mass.probe_apply_symm
#print axioms KAWA.Mass.probe_eq_zero
#print axioms KAWA.Mass.probe_pos
