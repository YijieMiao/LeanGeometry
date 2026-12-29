module

import DimensionHeat
import Mathlib.Util.AssertNoSorry

/-!
# Calls in both dimension branches of the short-time argument
-/

namespace KAWA
open Set
open scoped Manifold ContDiff

assert_no_sorry exists_real_coordinates
assert_no_sorry exists_flow_zero_dim

example (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin n → ℂ)) :=
  exists_real_coordinates n hn

example (n : ℕ) (hn : n ≠ 0)
    (P : ∀ m : ℕ, (EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin n → ℂ)) → Prop)
    (h : ∀ m, [Nonempty (Fin m)] → ∀ L, P m L) :
    ∃ m L, P m L := by
  obtain ⟨m, hm, ⟨L⟩⟩ := exists_real_coordinates n hn
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ⟨m,L,h m L⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω X] [T2Space X] [CompactSpace X]

example (g₀ : KahlerMetric 0 X) (T : ℝ) (hT : 0 < T) :
    ∃! w, SolvesKRF hT g₀ w :=
  exists_flow_zero_dim g₀ T hT

example (g₀ : KahlerMetric 0 X) :
    ∃ T : ℝ, ∃ hT : 0 < T, ∃! w, SolvesKRF hT g₀ w :=
  ⟨1, zero_lt_one, exists_flow_zero_dim g₀ 1 zero_lt_one⟩

end KAWA
