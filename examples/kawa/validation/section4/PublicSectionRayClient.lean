module

import KAWASection4

import Mathlib.Util.AssertNoSorry

/-! # The noncollapsed application without prescribing initial periods -/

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

example {p : ↥(closedForms 2 Surface)} {T : ℝ}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) :
    letI := moduleTopology ℝ (H11 2 Surface)
    ∃ r : ℝ, 0 < r ∧
      let q := r • ambientForm
      classOf 2 Surface q = classOf 2 Surface (p - T • ricciForm p hp) ∧
      Tendsto (fun t ↦ classOf 2 Surface (w t)) (𝓝[<] T) (𝓝 (classOf 2 Surface q)) ∧
      IsNefAndBig hp (classOf 2 Surface q) ∧
      (∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional w T g) ∧
      singularitySet w T = surfaceNullLocus q ∧ surfaceNullLocus q = range exceptional ∧
      IsIrreducibleAnalyticSubvariety (Fin 2 → ℂ) (singularitySet w T) :=
  noncollapsed_surface_flow hp hw hn

example {p : ↥(closedForms 2 Surface)} (hp : IsKahler p) {r : ℝ} (hr : 0 < r) :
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
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) :=
  ray_barrier hp hr

example : ∃ (p : ↥(closedForms 2 Surface)) (hp : IsKahler p)
    (T : ℝ) (w : ℝ → ↥(closedForms 2 Surface)) (q : ↥(closedForms 2 Surface)),
    IsForwardMaximal p w (ENNReal.ofReal T) ∧ 0 < T ∧
      classOf 2 Surface q = classOf 2 Surface (p - T • ricciForm p hp) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ∧
      singularitySet w T = surfaceNullLocus q ∧ surfaceNullLocus q = range exceptional ∧
      ∃ g : ↥(closedForms 2 offExceptional), OpenDomain.IsKahler g ∧
        SmoothTerminalOn offExceptional w T g := by
  let := moduleTopology ℝ (H11 2 Surface)
  obtain ⟨p,hp,h⟩ := example_4_2_initial
  obtain ⟨ht,_,_,_,_,_,_,w,hw,_,hn,_⟩ := example_4_2_flow p hp h
  obtain ⟨r,_,he,_,_,hl,hsing,hE,_⟩ := noncollapsed_surface_flow hp hw hn
  exact ⟨p,hp,_,w,r • ambientForm,hw,ht,he,hn,hsing,hE,hl⟩

assert_no_sorry KAWA.Ruled.noncollapsed_surface_flow
#print axioms KAWA.Ruled.noncollapsed_surface_flow
assert_no_sorry KAWA.Ruled.ray_barrier
#print axioms KAWA.Ruled.ray_barrier
assert_no_sorry KAWA.smooth_limit_of_poles
#print axioms KAWA.smooth_limit_of_poles

end KAWA.Ruled
