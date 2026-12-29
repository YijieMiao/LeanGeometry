module

import KAWARegular
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.CT.Reviewer

open Set Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder ENNReal

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
    {α p : ↥(closedForms n X)} {T : ℝ} {w : ℝ → ↥(closedForms n X)}

example [PreconnectedSpace X] (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (collapse : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t)
    (hc : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp) :
    singularitySet w T = integralNull α ∧ integralNull α = univ ∧
      IsAnalyticSubvariety (Fin n → ℂ) (singularitySet w T) :=
  collapsed_integralNull hp hw collapse hc

example (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (t : 0 < T)
    (hc : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    {V : Set X} (res : KahlerModification (n := n) m V) :
    Tendsto (fun t ↦ regularIntegral m V (w t)) (𝓝[<] T) (𝓝 (regularIntegral m V α)) :=
  tendsto_regularIntegral hp hw t hc res

example (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (t : 0 < T)
    (hc : classOf n X α = classOf n X p - (2 * Real.pi * T) • firstChernClass p hp)
    (res : HasModifications n X)
    (q : X → WithBot ℝ) (usc : UpperSemicontinuous q)
    (smooth : ∀ x, q x ≠ ⊥ → ContinuousAt q x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun z ↦ (q z).unbotD 0) x)
    {δ : ℝ} (pos : 0 < δ)
    (hessian : ∀ (e : Chart n X) z, z ∈ e.val.target → q (e.val.symm z) ≠ ⊥ →
      δ • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (q y).unbotD 0) ∘ e.val.symm)) z))
    (poles : {x | q x = ⊥} ⊆ integralNull α) {x₀ : X} (finite : q x₀ ≠ ⊥) :
    singularitySet w T = integralNull α ∧ integralNull α = {x | q x = ⊥} ∧
    (∀ x, x ∈ singularitySet w T ↔ ∃ (k : ℕ) (V : Set X), 0 < k ∧
      IsIrreducibleAnalyticSubvariety (Fin n → ℂ) V ∧ (regularPart (n := n) k V).Nonempty ∧
      x ∈ V ∧ Tendsto (fun s ↦ regularIntegral k V (w s)) (𝓝[<] T) (𝓝 0)) ∧
    ∃ U : Opens X, (U : Set X) = (integralNull α)ᶜ ∧
      ∃ (_ : Nonempty U) (g : ↥(closedForms n U)), OpenDomain.IsKahler g ∧
        SmoothTerminalOn U w T g :=
  regular_equality_from_barrier hp hw t hc res q usc smooth pos hessian poles finite

assert_no_sorry collapsed_integralNull
assert_no_sorry tendsto_regularIntegral
assert_no_sorry regular_equality_from_barrier
end KAWA.CT.Reviewer
