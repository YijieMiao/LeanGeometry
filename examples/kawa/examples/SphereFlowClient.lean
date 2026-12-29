module

import SphereFlow
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Sphere
open Set Filter
open scoped Topology Manifold ENNReal
local notation "P" => OnePoint ℂ
local notation "V" => (Fin 1 → ℂ)
local notation "F" => classOf 1 (OnePoint ℂ) fubiniStudy
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (a : ↥(closedForms 1 P)) (ha : IsKahler a) :
    (∀ (e : Chart 1 P) z, fubiniStudy.val e z =
      localDDC (fun y : V ↦ Real.log (1 + ‖y 0‖ ^ 2)) z) ∧
    topPowerIntegral fubiniStudy_kahler fubiniStudy = 2 * Real.pi ∧
    ricciForm fubiniStudy fubiniStudy_kahler = (2 : ℝ) • fubiniStudy ∧
    (2 * Real.pi) • firstChernClass a ha = (2 : ℝ) • F ∧
    (2 * Real.pi) • firstChernClass a ha ∈ kahlerCone 1 P ∧
    ∃ r : ℝ, 0 < r ∧ classOf 1 P a = r • F ∧
      kahlerMetricVolume ha = r * (2 * Real.pi) ∧
      (∀ t : ℝ, classOf 1 P a - (2 * Real.pi * t) • firstChernClass a ha =
        (r - 2*t) • F) ∧
      (∀ t : ℝ, classOf 1 P a - (2 * Real.pi * t) • firstChernClass a ha ∈
        kahlerCone 1 P ↔ 0 < r - 2*t) ∧
      flowTime a = ENNReal.ofReal (r/2) ∧
      classOf 1 P a - (2 * Real.pi * (r/2)) • firstChernClass a ha = 0 ∧
      ∃ w, IsForwardMaximal a w (ENNReal.ofReal (r/2)) ∧
        (∀ t ∈ Ico 0 (r/2), classOf 1 P (w t) = (r - 2*t) • F ∧
          flowVol ha w t = (r - 2*t) * (2 * Real.pi)) ∧
        Tendsto (flowVol ha w) (𝓝[<] (r/2)) (𝓝 0) :=
  projective_line_flow a ha

example (a : ↥(closedForms 1 P)) (ha : IsKahler a) :
    flowTime a = ENNReal.ofReal (kahlerMetricVolume ha / (4 * Real.pi)) := by
  obtain ⟨_,_,_,_,_,r,_,_,hv,_,_,ht,_⟩ := projective_line_flow a ha
  rw [ht,hv]
  congr 1
  have hp := Real.pi_pos
  field_simp
  ring

assert_no_sorry KAWA.Sphere.fubiniStudy
#print axioms KAWA.Sphere.fubiniStudy
assert_no_sorry KAWA.Sphere.fubiniStudy_kahler
#print axioms KAWA.Sphere.fubiniStudy_kahler
assert_no_sorry KAWA.Sphere.fubiniStudy_local
#print axioms KAWA.Sphere.fubiniStudy_local
assert_no_sorry KAWA.Sphere.fubiniStudy_coefficient
#print axioms KAWA.Sphere.fubiniStudy_coefficient
assert_no_sorry KAWA.Sphere.fubiniStudy_density
#print axioms KAWA.Sphere.fubiniStudy_density
assert_no_sorry KAWA.Sphere.fubiniStudy_ricci
#print axioms KAWA.Sphere.fubiniStudy_ricci
assert_no_sorry KAWA.Sphere.fubiniStudy_integral
#print axioms KAWA.Sphere.fubiniStudy_integral
assert_no_sorry KAWA.Sphere.fubiniStudy_top_integral
#print axioms KAWA.Sphere.fubiniStudy_top_integral
assert_no_sorry KAWA.Sphere.fubiniStudy_cone
#print axioms KAWA.Sphere.fubiniStudy_cone
assert_no_sorry KAWA.Sphere.projective_line_flow
#print axioms KAWA.Sphere.projective_line_flow

end KAWA.Sphere
