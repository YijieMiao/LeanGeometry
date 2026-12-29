module

import EFinitePoles
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EFinitePoles -/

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

open MeasureTheory

example {ι : Type*} (hp : IsKahler p) (s : Finset ι)
    (v : ι → X → WithBot ℝ) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i)
    (hm : ∀ i ∈ s, ∀ x, LogModelAt n (v i) x)
    (hl : ∀ i ∈ s, ∀ x, UpperLeviAt p α (c i) (v i) x)
    (hd : ∃ i ∈ s, Dense {x | v i x ≠ ⊥}) :
    ∃ (j : ι) (w : X → WithBot ℝ), j ∈ s ∧ 0 < c j ∧ (∀ i ∈ s, c j ≤ c i) ∧
      UpperSemicontinuous w ∧
      (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥) ∧
      {x | w x = ⊥} = ⋂ i ∈ s, {x | v i x = ⊥} ∧
      IsAnalyticSubvariety Q {x | w x = ⊥} ∧
      (∀ x, w x ≠ ⊥ → ContinuousAt w x ∧
        ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (w y).unbotD 0) x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → w (e.val.symm z) ≠ ⊥ →
        c j • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (w y).unbotD 0) ∘ e.val.symm)) z) :=
  finite_log_barrier hp s v c hc hm hl hd

example {ι : Type*} (hp : IsKahler p) (s : Finset ι)
    (v : ι → X → WithBot ℝ) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i)
    (hm : ∀ i ∈ s, ∀ x, LogModelAt n (v i) x)
    (hl : ∀ i ∈ s, ∀ x, UpperLeviAt p α (c i) (v i) x)
    (hd : ∃ i ∈ s, Dense {x | v i x ≠ ⊥})
    {Z : Set X} (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ s, v i x = ⊥) :
    IsAnalyticSubvariety Q Z ∧ ∃ w : X → WithBot ℝ,
      (∀ x, w x = ⊥ ↔ x ∈ Z) ∧ UpperSemicontinuous w ∧
      ∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) := by
  obtain ⟨_,w,_,_,_,hu,hL,he,hA,_⟩ := finite_log_barrier hp s v c hc hm hl hd
  have hh : {x | w x = ⊥} = Z := by
    rw [he]
    ext x
    simp only [hZ,Set.mem_iInter,Set.mem_ofPred_eq]
  refine ⟨hh ▸ hA,w,?_,hu,fun Ω ↦ (hL Ω).1⟩
  intro x
  rw [← hh]
  rfl

assert_no_sorry KAWA.CT.finite_log_barrier
#print axioms KAWA.CT.finite_log_barrier

end KAWA.CT
