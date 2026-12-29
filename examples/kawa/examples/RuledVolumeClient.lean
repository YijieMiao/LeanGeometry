module

import RuledVolume
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace KAWA.Ruled

open MeasureTheory
local notation "E" => EuclideanSpace ℂ (Fin 2)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Ruled.chart_volume
#print axioms KAWA.Ruled.chart_volume
assert_no_sorry KAWA.Ruled.weighted_volume
#print axioms KAWA.Ruled.weighted_volume
assert_no_sorry KAWA.Ruled.weighted_top
#print axioms KAWA.Ruled.weighted_top

example {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    kahlerMetricVolume hw =
      4 * ∫ y : E, (metricMatrix w (chart false true) y.ofLp).det.re :=
  chart_volume hw

example {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    kahlerMetricVolume (weighted_kahler hr hs) = 2 * Real.pi ^ 2 * (r ^ 2 + 2 * r * s) :=
  weighted_volume hr hs

example {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) (r s : ℝ) :
    topPowerIntegral hw (r • ambientForm + s • baseForm) =
      4 * Real.pi ^ 2 * (r ^ 2 + 2 * r * s) :=
  weighted_top hw r s

example {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) (x y : ℝ) :
    topPowerIntegral hw (((x + y) / (2 * Real.pi)) • ambientForm +
      (-y / (2 * Real.pi)) • baseForm) = x ^ 2 - y ^ 2 := by
  rw [weighted_top]
  field_simp
  ring

example : ∃ (w : ↥(closedForms 2 Surface)) (hw : IsKahler w),
    topPowerIntegral hw w = 15 ∧ kahlerMetricVolume hw = 15 / 2 ∧
    kahlerMetricVolume hw ≠ topPowerIntegral hw w := by
  have hr : 0 < 3 / (2 * Real.pi) := by positivity
  have hs : 0 < 1 / (2 * Real.pi) := by positivity
  refine ⟨_,weighted_kahler hr hs,?_⟩
  rw [weighted_top,weighted_volume hr hs]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    norm_num

end KAWA.Ruled
