module

import FlowApplication
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}

assert_no_sorry positive_flow_time
#print axioms positive_flow_time
assert_no_sorry metric_estimates_of_time_gap
#print axioms metric_estimates_of_time_gap

example (hb : IsKahler b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) (k : ℕ) :
    0 < flowTime b ∧ ∃ C : ℝ, ∃ w : ℝ → ↥(closedForms n X),
      w 0 = b ∧ IsKahlerRicciFlowOn b w (flowTime b) ∧
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < flowTime b →
        OpenDomain.formCKNorm b (w t) k univ ≤ C := by
  obtain ⟨C,hC⟩ := metric_estimates_of_time_gap hb hgap k
  obtain ⟨w,h₀,hw⟩ := exists_flow_on_flowTime b
  exact ⟨positive_flow_time hb,C,w,h₀,hw,hC w hw⟩

end KAWA
