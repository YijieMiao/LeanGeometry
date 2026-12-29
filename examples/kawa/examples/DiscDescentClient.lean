module

import DiscDescent
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter Metric
open scoped Topology Manifold ContDiff
local notation "D" => ball (0 : ℂ) 1
local notation "V" => (Fin 1 → ℂ)

assert_no_sorry KAWA.disc_schwarz_pick
#print axioms KAWA.disc_schwarz_pick
assert_no_sorry KAWA.exists_disc_metric
#print axioms KAWA.exists_disc_metric

example {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hh : DifferentiableOn ℂ h D) (hgm : MapsTo g D D) (hhm : MapsTo h D D)
    (hi : LeftInvOn h g D) {a : ℂ} (ha : a ∈ D) :
    ‖deriv g a‖ * (1 - ‖a‖ ^ 2) = 1 - ‖g a‖ ^ 2 :=
  disc_schwarz_pick hg hh hgm hhm hi ha

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]

example (hU : ∀ (e : Chart 1 X) z, z ∈ e.val.target → ‖z 0‖ < 1)
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g D ∧ DifferentiableOn ℂ h D ∧
        MapsTo g D D ∧ MapsTo h D D ∧ LeftInvOn h g D ∧
        (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] (fun w ↦ g (w 0))) :
    ∃ (b : ↥(closedForms 1 X)) (hb : IsKahler b),
      (∀ (e : Chart 1 X) z, z ∈ e.val.target →
        b.val e z = -localDDC (fun y : V ↦ Real.log (1 - ‖y 0‖ ^ 2)) z) ∧
      (∀ (e : Chart 1 X) z, z ∈ e.val.target →
        metricMatrix b e z 0 0 = (((1 - ‖z 0‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) ∧
      ricciForm b hb = (-2 : ℝ) • b :=
  exists_disc_metric hU ht

example (hU : ∀ (e : Chart 1 X) z, z ∈ e.val.target → ‖z 0‖ < 1)
    (ht : ∀ (e f : Chart 1 X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source →
      ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g D ∧ DifferentiableOn ℂ h D ∧
        MapsTo g D D ∧ MapsTo h D D ∧ LeftInvOn h g D ∧
        (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] (fun w ↦ g (w 0)))
    {w : ↥(closedForms 1 X)} (hw : IsKahler w) :
    ∃ (b : ↥(closedForms 1 X)) (hb : IsKahler b),
      ricciForm b hb = (-2 : ℝ) • b ∧
      (2 * Real.pi) • firstChernClass w hw = (-2 : ℝ) • classOf 1 X b := by
  obtain ⟨b,hb,_,_,hr⟩ := exists_disc_metric hU ht
  refine ⟨b,hb,hr,?_⟩
  rw [firstChernClass_eq hw hb, firstChernClass, hr,
    smul_inv_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), map_smul]

end KAWA
