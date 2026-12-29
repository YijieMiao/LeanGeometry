module

import YCurveBarrier
import RLimit
import Mathlib.Util.AssertNoSorry

/-! KAWA Theorem 4.9 specialized to a connected compact Kähler curve,
and the consequent exclusion of singular points at positive limiting area. -/

open KAWA KAWA.CT KAWA.Yau Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {p α : ↥(closedForms 1 X)}
local notation "V" => (Fin 1 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.Yau.curve_integralNull_empty
assert_no_sorry KAWA.Yau.curve_positive
assert_no_sorry KAWA.Yau.curve_barrier

example (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) :
    integralNull α = ∅ := curve_integralNull_empty hp hv

example (hp : IsKahler p) (hv : 0 < topPowerIntegral hp α) :
    ∃ (u : FunR) (ε : ℝ), 0 < ε ∧ (∀ x, u x ≤ 0) ∧ IsKahler (α + ddC 1 X u) ∧
      IsKahler (α + ddC 1 X u + (-ε) • p) := curve_positive hp hv

example (hp : IsKahler p) (_ha : IsNef 1 X (classOf 1 X α))
    (hv : 0 < topPowerIntegral hp α) :
    ∃ (ψ : X → WithBot ℝ) (ε : ℝ), 0 < ε ∧ (∀ x, ψ x ≤ 0) ∧
      {x | ψ x = ⊥} = integralNull α ∧ UpperSemicontinuous ψ ∧
      (∀ Ω : PositiveVolume 1 X,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, ψ x ≠ ⊥) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∀ (e : Chart 1 X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
        ε • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) :=
  curve_barrier hp hv

example {w : ℝ → ↥(closedForms 1 X)} {T : ℝ}
    (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T) (ht : 0 < T)
    (he : classOf 1 X α = classOf 1 X p - (2 * Real.pi * T) • firstChernClass p hp)
    (hv : 0 < topPowerIntegral hp α) :
    singularitySet w T = ∅ := by
  obtain ⟨ψ,ε,hε,_,hpol,hu,_,hs,hbar⟩ := curve_barrier hp hv
  have hnull := curve_integralNull_empty hp hv
  have h := convergence_from_barrier hp hw ht he ψ hu hs hε hbar hpol.subset
    (by rw [hnull]; exact isClosed_empty) (by rw [hnull]; exact empty_ne_univ)
  exact subset_empty_iff.mp (h.1.trans hnull.subset)
