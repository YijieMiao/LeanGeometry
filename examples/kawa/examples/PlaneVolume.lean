module

public import PlaneMetric
public import SurfaceChartVolume
import RuledRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Plane Fubini–Study normalization in KAWA Example 3.16, equation (3.32) -/

public section
noncomputable section
namespace KAWA.Plane

open MeasureTheory
local notation "E" => EuclideanSpace ℂ (Fin 2)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- The same chart determinant identity applies to every Kähler metric on the plane. -/
theorem chart_volume {w : ↥(closedForms 2 Space)} (hw : IsKahler w) :
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    kahlerMetricVolume hw = 4 * ∫ y : E, (metricMatrix w (chart 0) y.ofLp).det.re := by
  refine surface_chart_volume hw (chart 0) target_eq ?_ _ (achart_zero 0)
  intro e z h₀ _
  obtain ⟨i,rfl⟩ := chart_cases e
  rw [overlap]
  fin_cases i <;> simp [lift,h₀]

theorem fubiniStudy_volume : kahlerMetricVolume fubiniStudy_kahler = 2 * Real.pi ^ 2 := by
  rw [chart_volume]
  have hi := Ruled.radial_integral 1 0
  simp only [one_pow,one_mul,mul_one,mul_zero,zero_div,add_zero] at hi
  simp_rw [fubiniStudy_matrix,Ruled.ambientM_det,Complex.ofReal_re,ite_true]
  rw [hi]
  ring

/-- The integral on the right side of (3.32), in the lecture's normalization. -/
theorem fubiniStudy_top :
    topPowerIntegral fubiniStudy_kahler fubiniStudy = 4 * Real.pi ^ 2 := by
  rw [topPowerIntegral_eq_volume fubiniStudy_kahler fubiniStudy_kahler,
    ← kahlerMetricVolume,fubiniStudy_volume]
  norm_num [Nat.factorial]
  ring

theorem normalized_self_intersection :
    (1 / (4 * Real.pi ^ 2)) * topPowerIntegral fubiniStudy_kahler fubiniStudy = 1 := by
  rw [fubiniStudy_top,one_div,inv_mul_cancel₀ (by positivity)]

end KAWA.Plane
