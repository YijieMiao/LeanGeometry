module

public import SignedChart
public import PlaneForms
public import RuledCorrection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The projective line is dual to the normalized Fubini–Study class

Compare the signed top integrals on the common chart. This avoids assuming
a pushforward formula for the blowdown or a description of plane cohomology.
-/

public section
noncomputable section
namespace KAWA.Plane
open Ruled
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

theorem blowdown_top {w : ↥(closedForms 2 Surface)} (hw : IsKahler w)
    (p : ↥(closedForms 2 Space)) :
    topPowerIntegral hw (blowdownForm p) =
      topPowerIntegral fubiniStudy_kahler p := by
  rw [signed_chart_top (Ruled.chart false true) (fun _ h ↦ Ruled.chart_volume h),
    signed_chart_top (chart 0) (fun _ h ↦ chart_volume h)]
  simp only [metricMatrix_blowdownForm]

theorem line_dual (p : ↥(closedForms 2 Space)) :
    let q := (2 * Real.pi)⁻¹ • fubiniStudy
    (topPowerIntegral fubiniStudy_kahler (p + q) -
      topPowerIntegral fubiniStudy_kahler p - topPowerIntegral fubiniStudy_kahler q) / 2 =
      topPowerIntegral Sphere.fubiniStudy_kahler (lineForm p) := by
  have hw := weighted_kahler zero_lt_one zero_lt_one
  have hq : classOf 2 Surface (blowdownForm ((2 * Real.pi)⁻¹ • fubiniStudy)) =
      classOf 2 Surface (representative 1 0) := by
    rw [map_smul,blowdownForm_fubiniStudy,map_smul,representative_class,one_smul,zero_smul,
      add_zero]
    rfl
  dsimp only
  rw [← blowdown_top hw,← blowdown_top hw,← blowdown_top hw,map_add,
    topPowerIntegral_eq_of_class_eq hw hq,
    topPowerIntegral_eq_of_class_eq hw (b := blowdownForm p +
      blowdownForm ((2 * Real.pi)⁻¹ • fubiniStudy)) (a := blowdownForm p + representative 1 0)
      (by rw [map_add,map_add,hq])]
  exact (duality hw (blowdownForm p)).1

end KAWA.Plane
