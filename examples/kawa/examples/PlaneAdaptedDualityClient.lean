module

import KAWAExamples
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Plane
open Set Ruled
open scoped Manifold ContDiff
local notation "W" => (Fin 3 → ℂ)
set_option maxHeartbeats 1900000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0)

example (u : ↥(closedForms 2 Space)) :
    let q := (2 * Real.pi)⁻¹ • fubiniStudy
    (topPowerIntegral fubiniStudy_kahler (u + q) -
      topPowerIntegral fubiniStudy_kahler u - topPowerIntegral fubiniStudy_kahler q) / 2 =
      topPowerIntegral Sphere.fubiniStudy_kahler (adaptedLineForm p ℓ h u) :=
  adapted_line_dual p ℓ h u

example (u : ↥(closedForms 2 Surface)) (hu : IsKahler u) :
    let A := (2 * Real.pi)⁻¹ • classOf 2 Surface (adaptedBlowdownForm p ℓ h fubiniStudy)
    firstChernClass u hu = (3:ℝ) • A - b ∧
    ∃ x y : ℝ, classOf 2 Surface u = x • A + y • b ∧ 0 < -y ∧ -y < x ∧
      flowTime u = ENNReal.ofReal (min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))) :=
  adapted_lifespan p ℓ h u hu

example (u : ↥(closedForms 2 Surface)) (hu : IsKahler u) {x y : ℝ}
    (hc : classOf 2 Surface u =
      x • ((2 * Real.pi)⁻¹ • classOf 2 Surface (adaptedBlowdownForm p ℓ h fubiniStudy)) + y • b) :
    let T := min ((x+y)/(4*Real.pi)) (-y/(2*Real.pi))
    ∃ w, IsForwardMaximal u w (ENNReal.ofReal T) ∧
      (∀ t ∈ Ico 0 T, flowVol hu w t = ((x-6*Real.pi*t)^2 - (-y-2*Real.pi*t)^2)/2) := by
  rw [adapted_class] at hc
  obtain ⟨_,_,_,_,_,_,w,hw,hm,_⟩ := blowup_flow u hu hc
  exact ⟨w,hw,fun t ht ↦ (hm t ht).2.2⟩

end KAWA.Plane

assert_no_sorry KAWA.biholoPull_add
#print axioms KAWA.biholoPull_add
assert_no_sorry KAWA.biholoPull_top
#print axioms KAWA.biholoPull_top
assert_no_sorry KAWA.Plane.adapted_line_dual
#print axioms KAWA.Plane.adapted_line_dual
assert_no_sorry KAWA.Plane.adapted_class
#print axioms KAWA.Plane.adapted_class
assert_no_sorry KAWA.Plane.adapted_lifespan
#print axioms KAWA.Plane.adapted_lifespan
