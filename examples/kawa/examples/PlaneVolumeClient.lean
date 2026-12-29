module

import PlaneVolume
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Ring

noncomputable section
namespace KAWA.Plane

open MeasureTheory
local notation "E" => EuclideanSpace ℂ (Fin 2)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Plane.chart_volume
#print axioms KAWA.Plane.chart_volume
assert_no_sorry KAWA.Plane.fubiniStudy_volume
#print axioms KAWA.Plane.fubiniStudy_volume
assert_no_sorry KAWA.Plane.fubiniStudy_top
#print axioms KAWA.Plane.fubiniStudy_top
assert_no_sorry KAWA.Plane.normalized_self_intersection
#print axioms KAWA.Plane.normalized_self_intersection

example {w : ↥(closedForms 2 Space)} (hw : IsKahler w) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    kahlerMetricVolume hw = 4 * ∫ y : E, (metricMatrix w (chart 0) y.ofLp).det.re :=
  chart_volume hw

example : kahlerMetricVolume fubiniStudy_kahler = 2 * Real.pi ^ 2 :=
  fubiniStudy_volume

example : topPowerIntegral fubiniStudy_kahler fubiniStudy = 4 * Real.pi ^ 2 :=
  fubiniStudy_top

example : (1 / (4 * Real.pi ^ 2)) * topPowerIntegral fubiniStudy_kahler fubiniStudy = 1 :=
  normalized_self_intersection

example : topPowerIntegral fubiniStudy_kahler fubiniStudy =
    2 * kahlerMetricVolume fubiniStudy_kahler := by
  rw [fubiniStudy_top,fubiniStudy_volume]
  ring

end KAWA.Plane
