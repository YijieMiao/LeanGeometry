module

import YPositive
import Mathlib.Util.AssertNoSorry

namespace KAWA.Yau
open Filter Set Matrix
open scoped Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

example (a : ↥(closedForms n X)) (e : Chart n X) {x : X} (hx : x ∈ e.val.source)
    (h : (metricMatrix a e (e.val x)).PosDef) :
    ∀ᶠ y in 𝓝 x, (metricMatrix a e (e.val y)).PosDef :=
  positive_near a e hx h

-- Apply local persistence to the entire positive locus in one chart.
example (a : ↥(closedForms n X)) (e : Chart n X) :
    IsOpen {y : X | y ∈ e.val.source ∧ (metricMatrix a e (e.val y)).PosDef} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  exact (e.val.open_source.eventually_mem hx.1).and (positive_near a e hx.1 hx.2)

assert_no_sorry KAWA.Yau.positive_near
#print axioms KAWA.Yau.positive_near

end KAWA.Yau
