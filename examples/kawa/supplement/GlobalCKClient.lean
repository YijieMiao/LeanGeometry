module

import GlobalCK
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.OpenDomain
open Set Filter Complex RealChart TopologicalSpace
open scoped Manifold ContDiff ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

variable [CompactSpace X]

assert_no_sorry global_form_bounds
#print axioms global_form_bounds
assert_no_sorry local_form_bounds
#print axioms local_form_bounds
assert_no_sorry formCKNorm
#print axioms formCKNorm
assert_no_sorry formCKNorm_le
#print axioms formCKNorm_le
assert_no_sorry formCKNorm_empty
#print axioms formCKNorm_empty
assert_no_sorry mem_mixedOrders
#print axioms mem_mixedOrders
assert_no_sorry mixedSize_eq
#print axioms mixedSize_eq
assert_no_sorry mixedSize_le_intrinsicSize
#print axioms mixedSize_le_intrinsicSize
assert_no_sorry RealChart.christoffel_chartJ
#print axioms RealChart.christoffel_chartJ

example (hb : KAWA.IsKahler b) {N : ℝ} (hN : 0 < N) (k : ℕ) :
    ∃ C : ℝ, ∀ (T : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), KAWA.IsKahlerRicciFlowOn b w T →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → formCKNorm b (w t) k univ ≤ C :=
  global_form_bounds hb hN k

example (hb : IsKahler b) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    christoffel (chartMetric b e) z u (I • v) =
      I • christoffel (chartMetric b e) z u v :=
  christoffel_chartJ b e hz (fun p hp ↦ by rw [chartMetric_apply b e hz]; exact hb _ _ hz p hp) u v

end KAWA.OpenDomain
