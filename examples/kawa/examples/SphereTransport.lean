module

public import CurveDegree
public import SphereFlow
public import BiholoRicci
public import VolumeTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # KAWA 3.12 on every curve biholomorphic to the projective line -/

public section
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

theorem projective_line_transport (g : Diffeomorph J J X P ω) (hp : IsKahler p) :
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
        Tendsto (flowVol hp w) (𝓝[<] (r/2)) (𝓝 0) := by
  let : ConnectedSpace X := g.symm.surjective.connectedSpace g.symm.continuous
  let b := biholoPull g fubiniStudy
  have hb : IsKahler b := biholoPull_kahler g fubiniStudy_kahler
  have hv : kahlerMetricVolume hb = 2*Real.pi :=
    (biholoPull_volume g fubiniStudy_kahler).trans fubiniStudy_integral
  have hi : topPowerIntegral hb b = 2 * Real.pi := by
    rw [topPowerIntegral_eq_volume hb hb,← kahlerMetricVolume,Nat.factorial_one,Nat.cast_one,
      one_mul,hv]
  have hric : ricciForm b hb = (2 : ℝ) • b :=
    biholoPull_einstein g fubiniStudy_kahler fubiniStudy_ricci
  have hc : (2*Real.pi) • firstChernClass p hp = (2 : ℝ) • classOf 1 X b := by
    rw [← ricciVolume_class hp (kahlerVolume b hb),← ricciForm,hric,map_smul]
  obtain ⟨r,hr,h⟩ := curve_kahler_class hb hp
  obtain ⟨ht,he,hk,h0,w,hw,hm,hl⟩ := positive_curve_extinction hb hric hp hr h
  refine ⟨hi,hv,hric,hc,?_,?_,r,hr,h,?_,he,hk,ht,h0,w,hw,?_,hl⟩
  · rw [hc,curve_cone hb]
    norm_num
  · intro α
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact curve_kahler_class hb hq
    rintro ⟨s,hs,rfl⟩
    exact (curve_cone hb s).mpr hs
  · rw [curve_volume_of_class hb hp h,hv]
  intro t h'
  rw [← hv]
  exact hm t h'

end KAWA
