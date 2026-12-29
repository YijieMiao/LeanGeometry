module

import ZeroHeat
import Mathlib.Util.AssertNoSorry

/-!
# Graph estimates and the actual metric heat operator in dimension zero
-/

namespace KAWA
open Set
open scoped Manifold ContDiff

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

local notation "V" => (Fin 0 → ℂ)
local notation "M" => Matrix (Fin 0) (Fin 0) ℂ
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X] [CompactSpace X]
  {s : Finset X} {e : X → Chart 0 X} {K U : X → Set (Fin 0 → ℂ)} {α : ℝ}
local notation "G" => (chartForcing s e K α)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K

assert_no_sorry exists_heat_isometry_zero_dim
assert_no_sorry exists_heat_bounds_zero_dim

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) :
    ∃ F : ↥D ≃ₗᵢ[ℝ] ↥G, ∀ (A : P → M) u p, (F u).val.1 (chartPoint e p) = chartHeat A u p :=
  exists_heat_isometry_zero_dim hc hα

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (A : P → M) :
    (∀ u : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p = f.val.1 (chartPoint e p)) → ‖u‖ ≤ ‖f‖) ∧
    (∀ u v : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p - chartHeat A v p = f.val.1 (chartPoint e p)) →
      ‖u - v‖ ≤ ‖f‖) ∧
    (∀ f : ↥G, ∃! u : ↥D, ∀ p, chartHeat A u p = f.val.1 (chartPoint e p)) :=
  exists_heat_bounds_zero_dim U hc hα A

example (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (w : ℝ → ↥(closedForms 0 X)) :
    ∀ a : ↥(Icc (0 : ℝ) 1), ∀ f : ↥G, ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p =
        f.val.1 (chartPoint e p) := by
  intro a f
  exact ((exists_heat_bounds_zero_dim U hc hα
    (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2)).2.2 f).exists

end KAWA
