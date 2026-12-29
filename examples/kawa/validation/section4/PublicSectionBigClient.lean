module

import KAWASection4

import Mathlib.Util.AssertNoSorry

/-! # The blowup application of §4.2, for arbitrary representatives -/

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

example {p β : ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hn : IsNef 2 Surface (classOf 2 Surface β)) (ht : 0 < topPowerIntegral hp β) :
    ∃ (q : ↥(closedForms 2 Surface)) (ψ : Surface → WithBot ℝ),
      classOf 2 Surface q = classOf 2 Surface β ∧
      (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) ∧
      (surfaceNullLocus q = ∅ ∨ surfaceNullLocus q = range exceptional) ∧
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus q) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target →
        e.val.symm z ∉ surfaceNullLocus q →
        ε • metricMatrix p e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) :=
  blowup_barrier hp hn ht

example {T : ℝ} {p : ↥(closedForms 2 Surface)}
    {w : ℝ → ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T)) :
    IsAnalyticSubvariety (Fin 2 → ℂ) (singularitySet w T) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) ↔
      singularitySet w T = range exceptional) ∧
    (Tendsto (flowVol hp w) (𝓝[<] T) (𝓝 0) ↔ singularitySet w T = univ) :=
  blowup_singular_dichotomy hp hw

assert_no_sorry KAWA.Ruled.blowup_barrier
#print axioms KAWA.Ruled.blowup_barrier
assert_no_sorry KAWA.Ruled.blowup_singular_dichotomy
#print axioms KAWA.Ruled.blowup_singular_dichotomy
assert_no_sorry KAWA.Ruled.kahler_null_empty
#print axioms KAWA.Ruled.kahler_null_empty
assert_no_sorry KAWA.printed_class_not_nef
#print axioms KAWA.printed_class_not_nef
assert_no_sorry KAWA.printed_background_class
#print axioms KAWA.printed_background_class

end KAWA.Ruled
