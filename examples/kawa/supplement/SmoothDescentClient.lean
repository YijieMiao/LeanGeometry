module

import SmoothDescent
import LeanGeometry.KahlerRicciFlow.MetricLinearization
import Mathlib.Util.AssertNoSorry

/-!
# Smooth local families on the real chart cover

Use the surjection supplied by the covering condition to descend smooth
parameter dependence from chart pieces to the global forcing space.
-/

open Filter Set LeanGeometry
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LeanGeometry.holderGraph

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ} {π : P → X}
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)

assert_no_sorry exists_smooth_descent

example (hπ : Function.Surjective π)
    {F : E → G} {x : E} (hF : ContDiffAt ℝ ∞ F x)
    (hov : ∀ᶠ y in 𝓝 x, ∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q) :
    ∃ g : E → H, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, ∀ p, (g y).val.1 (π p) = (F y).val.1 p :=
  exists_smooth_descent hπ hF hov

end LeanGeometry.holderGraph

namespace KAWA

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ}

local notation "π" => (chartPoint (s := s) (K := K) e)

example (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    {F : E → ↥(chartPieces s K α)} {x : E} (hF : ContDiffAt ℝ ∞ F x)
    (hov : ∀ᶠ y in 𝓝 x, ∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q) :
    ∃ g : E → ↥(chartForcing s e K α), ContDiffAt ℝ ∞ g x ∧
      ∀ᶠ y in 𝓝 x, ∀ p, (g y).val.1 (π p) = (F y).val.1 p := by
  have hπ : Function.Surjective π := by
    rintro ⟨z,t⟩
    obtain ⟨i,hi,hz,hk⟩ := hc z
    exact ⟨⟨⟨i,hi⟩,⟨(t.val,(e i).val z),t.property,interior_subset hk⟩⟩,
      Prod.ext ((e i).val.left_inv hz) rfl⟩
  exact holderGraph.exists_smooth_descent hπ hF hov

end KAWA
