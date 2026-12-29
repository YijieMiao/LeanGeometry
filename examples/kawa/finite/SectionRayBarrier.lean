module

public import SectionNullRay
public import SectionWeightedExample
import Mathlib.Tactic.Positivity

/-! # Theorem 4.9 on the entire positive ray of the blowdown pullback -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "L" => ((2 * Real.pi)⁻¹ • ambientForm)

open scoped MatrixOrder
private local instance : MeasurableSpace Surface := borel Surface

theorem ray_barrier {p : ↥(closedForms 2 Surface)} (hp : IsKahler p) {r : ℝ} (hr : 0 < r) :
    let q := r • ambientForm
    surfaceNullLocus q = range exceptional ∧
    ∃ ψ : Surface → WithBot ℝ, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus q) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target →
        e.val.symm z ∉ surfaceNullLocus q →
        ε • metricMatrix p e z ≤ metricMatrix q e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
  let s := r / 2
  have hs : 0 < s := half_pos hr
  obtain ⟨ε,hε,hb⟩ := exceptional_barrier p hs
  rw [show 2*s = r by exact mul_div_cancel₀ _ two_ne_zero] at hb
  intro q
  have hn : surfaceNullLocus q = range exceptional := null_ambient_ray hr
  refine ⟨hn,poleLog s,poleLog_usc hs,poleLog_nonpos hs,
    fun Θ ↦ poleLog_integrable hp Θ hs,?_,poleLog_regular hs,ε,hε,?_⟩
  · exact fun x ↦ by rw [hn,poleLog_bot_iff hs]
  · intro e z hz hx
    rw [hn] at hx
    rw [poleLog_unbot]
    exact hb e z hz ((poleWeight_pos_iff hs _).mpr hx)

end KAWA.Ruled
