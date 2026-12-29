module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! Exponential transform with a common smooth witness at every point. -/

open KAWA KAWA.Yau
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.Yau.exp_lower

example (hp : IsKahler p) (u : FunR) (A m : ℝ) (hA : 0 < A) :
    ∃ w : FunR, (∀ x, w x = Real.exp (-A * (u x - m))) ∧
      ∀ x, -(A * w x) * metricTrace hp (ddC n X u) x ≤ metricTrace hp (ddC n X w) x :=
  exp_lower hp u A m hA
