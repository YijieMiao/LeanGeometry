module

import SphereTransport
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 1 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms 1 X)}
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

local notation "P" => OnePoint ℂ
local notation "J" => 𝓘(ℂ,V)
open Sphere

example (g : Diffeomorph J J X P ω) (hp : IsKahler p) :
    let b := biholoPull g fubiniStudy
    let hb := biholoPull_kahler g fubiniStudy_kahler
    topPowerIntegral hb b = 2*Real.pi ∧ kahlerMetricVolume hb = 2*Real.pi ∧
    ricciForm b hb = (2 : ℝ) • b ∧
    (2*Real.pi) • firstChernClass p hp = (2 : ℝ) • classOf 1 X b ∧
    (2*Real.pi) • firstChernClass p hp ∈ kahlerCone 1 X ∧
    (∀ α : H11 1 X, α ∈ kahlerCone 1 X ↔ ∃ r : ℝ, 0 < r ∧ α = r • classOf 1 X b) ∧
    ∃ r : ℝ, 0 < r ∧ classOf 1 X p = r • classOf 1 X b ∧
      kahlerMetricVolume hp = r * (2 * Real.pi) ∧
      (∀ t : ℝ, classOf 1 X p - (2*Real.pi*t) • firstChernClass p hp =
        (r-2*t) • classOf 1 X b) ∧
      (∀ t : ℝ, classOf 1 X p - (2*Real.pi*t) • firstChernClass p hp ∈
        kahlerCone 1 X ↔ 0 < r-2*t) ∧
      flowTime p = ENNReal.ofReal (r/2) ∧
      classOf 1 X p - (2*Real.pi*(r/2)) • firstChernClass p hp = 0 ∧
      ∃ w, IsForwardMaximal p w (ENNReal.ofReal (r/2)) ∧
        (∀ t ∈ Ico 0 (r/2), classOf 1 X (w t) = (r-2*t) • classOf 1 X b ∧
          flowVol hp w t = (r-2*t) * (2*Real.pi)) ∧
        Tendsto (flowVol hp w) (𝓝[<] (r/2)) (𝓝 0) :=
  projective_line_transport g hp

variable [ConnectedSpace X]

example (hp : IsKahler p) :
    let D := topPowerIntegral hp (ricciForm p hp)
    let A := kahlerMetricVolume hp
    let T := if 0 < D then ENNReal.ofReal (A/D) else ⊤
    (∀ t : ℝ, classOf 1 X p - (2 * Real.pi * t) • firstChernClass p hp =
      (1 - t * (D/A)) • classOf 1 X p) ∧
    (∀ t : ℝ, classOf 1 X p - (2 * Real.pi * t) • firstChernClass p hp ∈
      kahlerCone 1 X ↔ 0 < A - t*D) ∧ flowTime p = T ∧
    ∃ w, IsForwardMaximal p w T ∧
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
        classOf 1 X (w t) = (1 - t * (D/A)) • classOf 1 X p ∧ flowVol hp w t = A - t*D := curve_degree_flow hp

example (hp : IsKahler p) : ℝ ≃ₗ[ℝ] H11 1 X := curveBasis hp

end KAWA

assert_no_sorry KAWA.integral_class
#print axioms KAWA.integral_class
assert_no_sorry KAWA.curve_class_injective
#print axioms KAWA.curve_class_injective
assert_no_sorry KAWA.curveBasis_apply
#print axioms KAWA.curveBasis_apply
assert_no_sorry KAWA.curve_degree_flow
#print axioms KAWA.curve_degree_flow
assert_no_sorry KAWA.realDiffeomorph
#print axioms KAWA.realDiffeomorph
assert_no_sorry KAWA.real_mfderiv
#print axioms KAWA.real_mfderiv
assert_no_sorry KAWA.realMetric_transfer
#print axioms KAWA.realMetric_transfer
assert_no_sorry KAWA.volume_transfer
#print axioms KAWA.volume_transfer
assert_no_sorry KAWA.biholoPull_volume
#print axioms KAWA.biholoPull_volume
assert_no_sorry KAWA.projective_line_transport
#print axioms KAWA.projective_line_transport
