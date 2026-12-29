module

import DiscMetric
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Disc
open Set Filter
open scoped Manifold ContDiff Topology
local notation "V" => (Fin 1 → ℂ)
local notation "B" => Metric.ball (0 : ℂ) 1
variable (Γ : Type*) [Group Γ] [MulAction Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain]

section Free
variable [ContinuousConstSMul Γ Domain] [IsCancelSMul Γ Domain]

example (e f : Chart 1 (Surface Γ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) :
    ∃ g : Γ, (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] fun w ↦ action g (w 0) :=
  deck_transition Γ e f z hz h

example [CompactSpace (Surface Γ)] (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    letI := manifold Γ hh
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b :=
  metric Γ hh

end Free

example [CompactSpace (Surface Γ)] [IsMulTorsionFree Γ]
    (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    letI := continuous_action Γ hh
    letI := free Γ
    letI := manifold Γ hh
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 (Surface Γ)) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b :=
  metric_of_torsionFree Γ hh

example [CompactSpace (Surface Γ)] [IsMulTorsionFree Γ]
    (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    letI := continuous_action Γ hh
    letI := free Γ
    letI := manifold Γ hh
    ∃ (b : ↥(closedForms 1 (Surface Γ))) (hb : IsKahler b),
      ricciForm b hb = (-2 : ℝ) • b := by
  let := continuous_action Γ hh
  let := free Γ
  let := manifold Γ hh
  obtain ⟨b,hb,_,_,hr⟩ := metric Γ hh
  exact ⟨b,hb,hr⟩

assert_no_sorry KAWA.Disc.Domain
#print axioms KAWA.Disc.Domain
assert_no_sorry KAWA.Disc.Surface
#print axioms KAWA.Disc.Surface
assert_no_sorry KAWA.Disc.domainConnected
#print axioms KAWA.Disc.domainConnected
assert_no_sorry KAWA.Disc.domainLocallyCompact
#print axioms KAWA.Disc.domainLocallyCompact
assert_no_sorry KAWA.Disc.surfaceConnected
#print axioms KAWA.Disc.surfaceConnected
assert_no_sorry KAWA.Disc.free
#print axioms KAWA.Disc.free
assert_no_sorry KAWA.Disc.action
#print axioms KAWA.Disc.action
assert_no_sorry KAWA.Disc.action_apply
#print axioms KAWA.Disc.action_apply
assert_no_sorry KAWA.Disc.action_mapsTo
#print axioms KAWA.Disc.action_mapsTo
assert_no_sorry KAWA.Disc.action_leftInvOn
#print axioms KAWA.Disc.action_leftInvOn
assert_no_sorry KAWA.Disc.continuous_action
#print axioms KAWA.Disc.continuous_action
assert_no_sorry KAWA.Disc.inclusion
#print axioms KAWA.Disc.inclusion
assert_no_sorry KAWA.Disc.quotient_local
#print axioms KAWA.Disc.quotient_local
assert_no_sorry KAWA.Disc.instCharted
#print axioms KAWA.Disc.instCharted
assert_no_sorry KAWA.Disc.target
#print axioms KAWA.Disc.target
assert_no_sorry KAWA.Disc.chart_symm
#print axioms KAWA.Disc.chart_symm
assert_no_sorry KAWA.Disc.deck_transition
#print axioms KAWA.Disc.deck_transition
assert_no_sorry KAWA.Disc.transition
#print axioms KAWA.Disc.transition
assert_no_sorry KAWA.Disc.manifold
#print axioms KAWA.Disc.manifold
assert_no_sorry KAWA.Disc.metric
#print axioms KAWA.Disc.metric
assert_no_sorry KAWA.Disc.metric_of_torsionFree
#print axioms KAWA.Disc.metric_of_torsionFree

end KAWA.Disc
