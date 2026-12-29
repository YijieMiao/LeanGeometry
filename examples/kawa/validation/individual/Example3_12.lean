import KAWASection35
import Mathlib.Util.AssertNoSorry

/-! # Public applications from the three topological hypotheses -/

noncomputable section
namespace KAWA.Uni
open Set Filter Topology TopologicalSpace RiemannDynamics KAWA.Disc
open scoped Manifold ContDiff Pointwise
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 2600000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped ENNReal
local notation "P" => OnePoint ℂ
open KAWA.Sphere

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ω X]
  [CompactSpace X] [T2Space X]

example (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ g : Diffeomorph J J X P ω, ∀ (p : ↥(closedForms 1 X)) (hp : IsKahler p),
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
  example_3_12 e

assert_no_sorry KAWA.Uni.example_3_12
#print axioms KAWA.Uni.example_3_12

end KAWA.Uni
