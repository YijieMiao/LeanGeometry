import UniSphere
import SphereTransport
import Mathlib.Util.AssertNoSorry

/-! # End-to-end client of the scalar to vector sphere conversion -/

noncomputable section
namespace KAWA.Uni
open Set Filter IsManifold
open scoped Topology Manifold ContDiff
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
local notation "C" => 𝓘(ℂ)
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

open scoped ENNReal
local notation "P" => OnePoint ℂ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold J ω M]

example : ∃ f : Diffeomorph J C P P ω, (∀ x, f x = x) ∧ (∀ x, f.symm x = x) :=
  ⟨sphereEquiv,sphereEquiv_apply,fun _ ↦ rfl⟩

example (g : letI := scalarCharted M
             Diffeomorph C C M P ω) :
    letI := scalarCharted M
    ∃ f : Diffeomorph J J M P ω, (∀ x, f x = g x) ∧ (∀ x, f.symm x = g.symm x) :=
  ⟨convertSphere g,convertSphere_apply g,convertSphere_symm_apply g⟩

example (h : letI := scalarCharted M
             Nonempty (Diffeomorph C C M P ω)) :
    Nonempty (Diffeomorph J J M P ω) := convertSphere_nonempty h

variable [T2Space M] [CompactSpace M]

example (h : letI := scalarCharted M
             Nonempty (Diffeomorph C C M P ω))
    (p : ↥(closedForms 1 M)) (hp : IsKahler p) :
    ∃ g : Diffeomorph J J M P ω,
      let b := biholoPull g Sphere.fubiniStudy
      let hb := biholoPull_kahler g Sphere.fubiniStudy_kahler
      topPowerIntegral hb b = 2*Real.pi ∧ kahlerMetricVolume hb = 2*Real.pi ∧
      ricciForm b hb = (2 : ℝ) • b ∧
      (2*Real.pi) • firstChernClass p hp = (2 : ℝ) • classOf 1 M b ∧
      (2*Real.pi) • firstChernClass p hp ∈ kahlerCone 1 M ∧
      (∀ α : H11 1 M, α ∈ kahlerCone 1 M ↔ ∃ r : ℝ, 0 < r ∧ α = r • classOf 1 M b) ∧
      ∃ r : ℝ, 0 < r ∧ classOf 1 M p = r • classOf 1 M b ∧
        kahlerMetricVolume hp = r * (2 * Real.pi) ∧
        (∀ t : ℝ, classOf 1 M p - (2*Real.pi*t) • firstChernClass p hp =
          (r-2*t) • classOf 1 M b) ∧
        (∀ t : ℝ, classOf 1 M p - (2*Real.pi*t) • firstChernClass p hp ∈
          kahlerCone 1 M ↔ 0 < r-2*t) ∧
        flowTime p = ENNReal.ofReal (r/2) ∧
        classOf 1 M p - (2*Real.pi*(r/2)) • firstChernClass p hp = 0 ∧
        ∃ w, IsForwardMaximal p w (ENNReal.ofReal (r/2)) ∧
          (∀ t ∈ Ico 0 (r/2), classOf 1 M (w t) = (r-2*t) • classOf 1 M b ∧
            flowVol hp w t = (r-2*t) * (2*Real.pi)) ∧
          Tendsto (flowVol hp w) (𝓝[<] (r/2)) (𝓝 0) := by
  obtain ⟨g⟩ := convertSphere_nonempty h
  exact ⟨g,projective_line_transport g hp⟩

assert_no_sorry KAWA.Uni.sphere_compatible
assert_no_sorry KAWA.Uni.sphereEquiv
assert_no_sorry KAWA.Uni.sphereEquiv_apply
assert_no_sorry KAWA.Uni.convertSphere
assert_no_sorry KAWA.Uni.convertSphere_apply
assert_no_sorry KAWA.Uni.convertSphere_symm_apply
assert_no_sorry KAWA.Uni.convertSphere_nonempty

#print axioms KAWA.Uni.sphere_compatible
#print axioms KAWA.Uni.sphereEquiv
#print axioms KAWA.Uni.sphereEquiv_apply
#print axioms KAWA.Uni.convertSphere
#print axioms KAWA.Uni.convertSphere_apply
#print axioms KAWA.Uni.convertSphere_symm_apply
#print axioms KAWA.Uni.convertSphere_nonempty

end KAWA.Uni
