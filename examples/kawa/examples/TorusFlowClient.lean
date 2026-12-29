module

import TorusFlow
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

local notation "V" => (Fin 1 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms 1 X)} {w : ℝ → ↥(closedForms 1 X)}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

example (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)]
    (r : ℝ) (hr : 0 < r) :
    ∃ (b : ↥(closedForms 1 (ℂ ⧸ Λ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (ℂ ⧸ Λ)) z, z ∈ e.val.target → metricMatrix b e z 0 0 = (r : ℂ)) ∧
      ricciForm b hb = 0 ∧
      ∀ (a : ↥(closedForms 1 (ℂ ⧸ Λ))) (ha : IsKahler a),
        firstChernClass a ha = 0 ∧ flowTime a = ⊤ ∧
        ∃ w, IsForwardMaximal a w ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
          classOf 1 (ℂ ⧸ Λ) (w t) = classOf 1 (ℂ ⧸ Λ) a ∧
          flowVol ha w t = kahlerMetricVolume ha :=
  torus_flow Λ r hr

assert_no_sorry KAWA.flat_curve_flow
#print axioms KAWA.flat_curve_flow
assert_no_sorry KAWA.torus_flow
#print axioms KAWA.torus_flow

end KAWA
