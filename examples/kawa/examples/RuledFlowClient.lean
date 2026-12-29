module

import RuledCorrection
import Mathlib.Util.AssertNoSorry

/-! # Public clients for KAWA Example 3.16 -/

noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024



example (c : H11 2 Surface) : ∃! q : ℝ × ℝ, c = q.1 • a + q.2 • b := coordinates c

example (x y : ℝ) : x • a + y • b ∈ kahlerCone 2 Surface ↔ 0 < -y ∧ -y < x := cone x y

example (w : ↥(closedForms 2 Surface)) (hw : IsKahler w) (p : ↥(closedForms 2 Surface)) :
    (classOf 2 Surface p ∈ kahlerCone 2 Surface ↔ 0 < topPowerIntegral hw p ∧
      0 < topPowerIntegral Sphere.fubiniStudy_kahler (restrictForm false p) ∧
      0 < topPowerIntegral Sphere.fubiniStudy_kahler (restrictForm true p)) ∧
    (classOf 2 Surface p ∈ kahlerCone 2 Surface ↔
      0 < topPowerIntegral hw p ∧ 0 < intersection hw p (representative 1 0) ∧
        0 < intersection hw p (representative 0 1)) := criterion hw p

example (w : ↥(closedForms 2 Surface)) (hw : IsKahler w) :
    topPowerIntegral hw (representative 1 0) =
      1 / (4 * Real.pi ^ 2) * topPowerIntegral Plane.fubiniStudy_kahler Plane.fubiniStudy ∧
    1 / (4 * Real.pi ^ 2) * topPowerIntegral Plane.fubiniStudy_kahler Plane.fubiniStudy = 1 :=
  hyperplane_square hw

example (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    {x y : ℝ} (h : classOf 2 Surface p = x • a + y • b) :
    let T := min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))
    firstChernClass p hp = (3 : ℝ) • a - b ∧ (0 < -y ∧ -y < x) ∧
    (∀ t : ℝ, classOf 2 Surface p - (2*Real.pi*t) • firstChernClass p hp =
      (x-6*Real.pi*t) • a + (y+2*Real.pi*t) • b) ∧
    (∀ t : ℝ, classOf 2 Surface p - (2*Real.pi*t) • firstChernClass p hp ∈
      kahlerCone 2 Surface ↔ t < T) ∧
    0 < T ∧ flowTime p = ENNReal.ofReal T ∧
    ∃ w, IsForwardMaximal p w (ENNReal.ofReal T) ∧
      (∀ t ∈ Ico 0 T, classOf 2 Surface (w t) =
        (x-6*Real.pi*t) • a + (y+2*Real.pi*t) • b ∧
        topPowerIntegral hp (w t) = (x-6*Real.pi*t)^2 - (-y-2*Real.pi*t)^2 ∧
        flowVol hp w t = ((x-6*Real.pi*t)^2 - (-y-2*Real.pi*t)^2)/2) ∧
      (x ≤ -3*y → T = (x+y)/(4*Real.pi) ∧
        Tendsto (fun t ↦ topPowerIntegral hp (w t)) (𝓝[<] T) (𝓝 0) ∧
        Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 0)) ∧
      (-3*y < x → T = -y/(2*Real.pi) ∧
        Tendsto (fun t ↦ topPowerIntegral hp (w t)) (𝓝[<] T) (𝓝 ((x+3*y)^2)) ∧
        Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 ((x+3*y)^2/2)) ∧ 0 < (x+3*y)^2/2) :=
  blowup_flow p hp h

example :
    ∃ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p),
      classOf 2 Surface p = (4 : ℝ) • a + (-1 : ℝ) • b ∧
      flowTime p = ENNReal.ofReal (1/(2*Real.pi)) ∧
      kahlerMetricVolume hp = 15/2 ∧ kahlerMetricVolume hp ≠ (4:ℝ)^2-(-1:ℝ)^2 ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal (1/(2*Real.pi))) ∧
        Tendsto (fun t ↦ topPowerIntegral hp (w t)) (𝓝[<] (1/(2*Real.pi))) (𝓝 1) ∧
        Tendsto (flowVol hp w) (𝓝[<] (1/(2*Real.pi))) (𝓝 (1/2)) ∧
        ¬ Tendsto (flowVol hp w) (𝓝[<] (1/(2*Real.pi))) (𝓝 1) := normalization_counterexample

example (p : ↥(closedForms 2 Surface)) (hp : IsKahler p) :
    ∃ x y : ℝ, classOf 2 Surface p = x • a + y • b ∧ 0 < -y ∧ -y < x ∧
      flowTime p = ENNReal.ofReal (min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))) :=
  blowup_lifespan p hp

end KAWA.Ruled

assert_no_sorry KAWA.Ruled.coordinates
#print axioms KAWA.Ruled.coordinates
assert_no_sorry KAWA.Ruled.basis_apply
#print axioms KAWA.Ruled.basis_apply
assert_no_sorry KAWA.Ruled.cone
#print axioms KAWA.Ruled.cone
assert_no_sorry KAWA.Ruled.criterion
#print axioms KAWA.Ruled.criterion
assert_no_sorry KAWA.Ruled.duality
#print axioms KAWA.Ruled.duality
assert_no_sorry KAWA.Ruled.hyperplane_square
#print axioms KAWA.Ruled.hyperplane_square
assert_no_sorry KAWA.Ruled.basis_intersections
#print axioms KAWA.Ruled.basis_intersections
assert_no_sorry KAWA.Ruled.chern
#print axioms KAWA.Ruled.chern
assert_no_sorry KAWA.Ruled.terminal_class
#print axioms KAWA.Ruled.terminal_class
assert_no_sorry KAWA.Ruled.blowup_flow
#print axioms KAWA.Ruled.blowup_flow
assert_no_sorry KAWA.Ruled.blowup_lifespan
#print axioms KAWA.Ruled.blowup_lifespan
assert_no_sorry KAWA.Ruled.normalization_counterexample
#print axioms KAWA.Ruled.normalization_counterexample
