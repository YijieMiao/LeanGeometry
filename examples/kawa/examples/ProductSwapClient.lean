module

import ProductSwap
import Mathlib.Util.AssertNoSorry

/-! # Testing the symmetry in every dimension and its use on complex surfaces -/

namespace KAWA

private theorem check_mixed_swap {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (a : ↥(closedForms n X)) (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target)
    (i j : Fin n) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y i i).re)) z) j j =
      leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y j j).re)) z) i i :=
  swap_levi_entries a e hz i j

private theorem check_surface_swap {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 2 → ℂ) X]
    (a : ↥(closedForms 2 X)) (e : Chart 2 X) (z : Fin 2 → ℂ) (hz : z ∈ e.val.target) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y 0 0).re)) z) 1 1 =
      leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y 1 1).re)) z) 0 0 :=
  swap_diagonal_levi a e hz

end KAWA

assert_no_sorry KAWA.swap_diagonal_levi
#print axioms KAWA.swap_diagonal_levi
assert_no_sorry KAWA.swap_levi_entries
#print axioms KAWA.swap_levi_entries
