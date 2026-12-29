module

import SmoothTimeDerivative
import Mathlib.Util.AssertNoSorry

/-! # Joint continuity of the spatial derivatives of time jets -/

namespace KAWA.SmoothTimeDerivativeClient
open Set
open scoped ContDiff Manifold

assert_no_sorry smooth_time_derivative
#print axioms smooth_time_derivative

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {T : ℝ}

local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (u : ℝ → FunR) (h : SmoothScalarFamily (n := n) (fun p ↦ u p.2 p.1) T)
    (m : ℕ) : ∃ v : ℝ → FunR, SmoothScalarFamily (n := n) (fun p ↦ v p.2 p.1) T ∧
      ∀ s ∈ Ico 0 T, ∀ x : X, v s x = iteratedDerivWithin m (fun r ↦ u r x) (Ico 0 T) s :=
  smooth_time_derivative h m

example (u : ℝ → FunR) (h : SmoothScalarFamily (n := n) (fun p ↦ u p.2 p.1) T)
    (e : Chart n X) (m k : ℕ) :
    ContinuousOn (fun p : ℝ × V ↦ iteratedFDeriv ℝ k
      (fun z ↦ iteratedDerivWithin m (fun r ↦ u r (e.val.symm z)) (Ico 0 T) p.1) p.2)
      (Ico 0 T ×ˢ e.val.target) := by
  obtain ⟨v,hv,he⟩ := smooth_time_derivative h m
  apply ((hv e).continuousOn_iteratedFDeriv e.val.open_target k).congr
  intro p hp
  have eq : (fun z ↦ iteratedDerivWithin m (fun r ↦ u r (e.val.symm z)) (Ico 0 T) p.1) =
      (fun z ↦ v p.1 (e.val.symm z)) := funext fun z ↦ (he p.1 hp.1 _).symm
  exact congrArg (fun f : V → ℝ ↦ iteratedFDeriv ℝ k f p.2) eq

end KAWA.SmoothTimeDerivativeClient
