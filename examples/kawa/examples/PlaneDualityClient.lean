module

import PlaneDuality
import PlaneFormClass
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Plane

example (p : ↥(closedForms 2 Space)) :
    (topPowerIntegral fubiniStudy_kahler (p + (2 * Real.pi)⁻¹ • fubiniStudy) -
      topPowerIntegral fubiniStudy_kahler p -
      topPowerIntegral fubiniStudy_kahler ((2 * Real.pi)⁻¹ • fubiniStudy)) / 2 =
      topPowerIntegral Sphere.fubiniStudy_kahler (lineForm p) := line_dual p

example : blowdownClass ((2 * Real.pi)⁻¹ • classOf 2 Space fubiniStudy) = Ruled.a := by
  rw [map_smul,blowdownClass_fubiniStudy,Ruled.a]

example (w : ↥(closedForms 2 Ruled.Surface)) (hw : IsKahler w)
    (p : ↥(closedForms 2 Space)) :
    topPowerIntegral hw (blowdownForm p) =
      topPowerIntegral fubiniStudy_kahler p := blowdown_top hw p

end KAWA.Plane

assert_no_sorry KAWA.signed_chart_top
#print axioms KAWA.signed_chart_top
assert_no_sorry KAWA.Plane.blowdown_top
#print axioms KAWA.Plane.blowdown_top
assert_no_sorry KAWA.Plane.line_dual
#print axioms KAWA.Plane.line_dual
assert_no_sorry KAWA.Plane.blowdownClass_fubiniStudy
#print axioms KAWA.Plane.blowdownClass_fubiniStudy
