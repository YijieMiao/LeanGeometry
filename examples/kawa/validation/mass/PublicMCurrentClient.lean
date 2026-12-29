module

import KAWAMass

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass
open scoped Distributions ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
variable (e : Chart n X)
local notation "V" => (Fin n → ℂ)

assert_no_sorry KAWA.Mass.imag
assert_no_sorry KAWA.Mass.imag_apply
assert_no_sorry KAWA.Mass.probe_diagonal
assert_no_sorry KAWA.Mass.current
assert_no_sorry KAWA.Mass.current_apply

noncomputable example (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := imag n
example (v : V) : imag n v = Complex.I • v := imag_apply n v

example (v : V) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) :
    probePair e v (Complex.I • v) φ = probe e v φ := probe_diagonal e v φ

variable (A : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ) →ₗ[ℝ] 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
  (hA : ∀ φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ), (∀ z, 0 ≤ φ z) → ∀ z, 0 ≤ A φ z)
  (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L)

noncomputable example :
    LocalRegularization.PositiveCurrent ⟨e.val.target, e.val.open_target⟩ (imag n) :=
  current e A hA T hT

example (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (v : Fin 2 → V) :
    (current e A hA T hT).act φ v = T (probePair e (v 0) (v 1) (A φ)) :=
  current_apply e A hA T hT φ v

-- Continuity of a polarized component needs no continuity hypotheses on A or T.
example (v w : V) :
    Continuous (fun φ ↦ T (probePair e v w (A φ))) := by
  have h := (ContinuousAlternatingMap.apply ℝ V ℝ ![v, w]).continuous.comp
    (current e A hA T hT).act.continuous
  change Continuous (fun φ ↦ (current e A hA T hT).act φ ![v, w]) at h
  simp_rw [current_apply] at h
  exact h

-- With the identity operator, positivity controls the original local tests.
example (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (hφ : ∀ z, 0 ≤ φ z) (v : V) :
    0 ≤ T (probePair e v (Complex.I • v) φ) := by
  have h := (current e LinearMap.id (fun _ h ↦ h) T hT).positive φ hφ v
  rw [current_apply] at h
  exact h

-- This is the coefficient identity required by the separate closedness proof.
example : (current e A hA T hT).IsClosed ↔
    ∀ (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ)) (v : Fin 3 → V),
      ∑ i : Fin 3, (-1) ^ i.val • T
        (probePair e (i.removeNth v 0) (i.removeNth v 1)
          (A (TestFunction.lineDerivCLM ℝ (v i) φ))) = (0 : ℝ) := by
  rw [LocalRegularization.PositiveCurrent.IsClosed]
  simp_rw [current_apply]

#print axioms KAWA.Mass.imag
#print axioms KAWA.Mass.imag_apply
#print axioms KAWA.Mass.probe_diagonal
#print axioms KAWA.Mass.current
#print axioms KAWA.Mass.current_apply
