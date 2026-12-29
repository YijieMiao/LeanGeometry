module

import FlatDescent
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Filter
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]

assert_no_sorry KAWA.exists_flat_metric
#print axioms KAWA.exists_flat_metric

example (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v = v) (r : ℝ) (hr : 0 < r) :
    ∃ (b : ↥(closedForms 1 X)) (hb : IsKahler b),
      (∀ (e : Chart 1 X) z, z ∈ e.val.target → metricMatrix b e z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 :=
  exists_flat_metric ht r hr

example (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
    ∃ c : V, f.val ∘ e.val.symm =ᶠ[𝓝 z] (fun w ↦ c + w)) (r : ℝ) (hr : 0 < r) :
    ∃ (b : ↥(closedForms 1 X)) (hb : IsKahler b),
      (∀ (e : Chart 1 X) z, z ∈ e.val.target → metricMatrix b e z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 := by
  refine exists_flat_metric ?_ r hr
  intro e f z hz hx v
  obtain ⟨c,hc⟩ := ht e f z hz hx
  rw [hc.fderiv_eq, fderiv_const_add, fderiv_fun_id]
  rfl

end KAWA
