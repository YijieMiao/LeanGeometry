module

import ECurrentPoles
import Mathlib.Util.AssertNoSorry

/-! # Public tests for ECurrentPoles -/

noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

open KAWA.Yau
variable {u : X → WithBot ℝ} {c : ℝ}

example {hp : IsKahler p} (h : RepresentsCurrent hp α c u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) :=
  current_off_poles h hf

example {hp : IsKahler p} (ha : IsNef n X (classOf n X α))
    (hc : 0 < c) (h : RepresentsCurrent hp α c u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hr : HasModifications n X) : integralNull α ⊆ {x | u x = ⊥} :=
  null_poles_of_current ha hc h hf hr

example {hp : IsKahler p} (ha : IsNef n X (classOf n X α))
    (hc : 0 < c) (h : RepresentsCurrent hp α c u) (hm : ∀ x, LogModelAt n u x)
    (hr : HasModifications n X) : integralNull α ⊆ {x | u x = ⊥} :=
  null_poles_of_log_current ha hc h hm hr

example {hp : IsKahler p} (ha : IsNef n X (classOf n X α)) (hc : 0 < c)
    (h : RepresentsCurrent hp α c u) (hm : ∀ x, LogModelAt n u x)
    (hr : HasModifications n X) (hh : {x | u x = ⊥} ⊆ integralNull α) :
    {x | u x = ⊥} = integralNull α ∧ IsAnalyticSubvariety Q (integralNull α) ∧
    UpperSemicontinuous u ∧
    (∀ x, x ∉ integralNull α → u x ≠ ⊥ ∧
      ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (u y).unbotD 0) x) ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∉ integralNull α →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) := by
  have he := Subset.antisymm hh (null_poles_of_log_current ha hc h hm hr)
  have hl := current_off_poles h (fun x hx ↦ ⟨(hm x).weak.continuousAt,(hm x).smooth hx⟩)
  obtain ⟨_,_,hu,_⟩ := h
  rw [← he]
  exact ⟨rfl,weakModel_poles (fun x ↦ (hm x).weak),hu,
    fun x hx ↦ ⟨hx,(hm x).smooth hx⟩,hl⟩

assert_no_sorry KAWA.CT.current_off_poles
#print axioms KAWA.CT.current_off_poles
assert_no_sorry KAWA.CT.null_poles_of_current
#print axioms KAWA.CT.null_poles_of_current
assert_no_sorry KAWA.CT.null_poles_of_log_current
#print axioms KAWA.CT.null_poles_of_log_current

end KAWA.CT
