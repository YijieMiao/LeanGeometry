module

import KAWAElliptic
import Mathlib.Util.AssertNoSorry
section
noncomputable section
namespace KAWA.Elliptic
open Filter Set Metric
open scoped Topology NNReal
set_option maxHeartbeats 1300000
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

example [CompleteSpace E] (F : E → Y) (L : E →L[ℝ] Y) (h : HasStrictFDerivAt F L 0)
    (hz : F 0 = 0) (B : E → Prop) (hb : B 0) (C : ℝ) (hc : 0 < C)
    (S : Y → Prop) (U : Set E) (hu : U ∈ 𝓝 0)
    (hi : ∀ᶠ x in 𝓝 (0 : E), B x → ∀ y, S y → ∃ z, B (x+z) ∧
      L z = y - F x ∧ ‖z‖ ≤ C*‖y - F x‖) :
    ∀ᶠ y in 𝓝 (0 : Y), S y → ∃ x ∈ U ∩ closure {x | B x}, F x = y :=
  open_by_corrections F L h hz B hb C hc S U hu hi

assert_no_sorry open_by_corrections
#print axioms open_by_corrections
end KAWA.Elliptic
