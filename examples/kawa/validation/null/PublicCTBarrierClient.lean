module

import KAWANull

import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.CT
open Filter Set MeasureTheory Function TopologicalSpace
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {u v : X → WithBot ℝ} {c d : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry log_barrier_properties
assert_no_sorry richberg_models
assert_no_sorry upperLevi_iff
assert_no_sorry weakModel_volume
assert_no_sorry model_integrable

example (hb : IsKahler b) (hm : ∀ x, LogModelAt n u x)
    (hd : Dense {x | u x ≠ ⊥}) (hl : ∀ x, UpperLeviAt b p c u x) :
    IsAnalyticSubvariety (Fin n → ℂ) {x | u x = ⊥} ∧ UpperSemicontinuous u ∧
    (∀ Ω : PositiveVolume n X,
      Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hb Ω) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hb Ω, u x ≠ ⊥) ∧
    (∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x) ∧
    ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix b e z ≤ metricMatrix p e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z) :=
  log_barrier_properties hb hm hd hl

example [PreconnectedSpace X] (hb : IsKahler b) (hm : ∀ x, WeakModelAt n u x)
    (y : X) (hy : u y ≠ ⊥) (Ω : PositiveVolume n X) :
    Integrable (fun x ↦ (u x).unbotD 0) (positiveVolumeMeasure hb Ω) ∧
    ∀ᵐ x ∂positiveVolumeMeasure hb Ω, u x ≠ ⊥ :=
  weakModel_volume hb hm (weakModel_dense hm hy) Ω

variable {ι : Type*} [Fintype ι] {V : Set X} {t : X → WithBot ℝ}
  {W K : ι → Set X} {φ : ι → X → WithBot ℝ}

example (hb : IsKahler b) (hc : 0 < c)
    (hopen : ∀ i, IsOpen (W i)) (hclosed : ∀ i, IsClosed (K i))
    (hsub : ∀ i, K i ⊆ W i) (hcover : ∀ x ∈ V, ∃ i, x ∈ K i)
    (hdense : V ⊆ closure {x | x ∈ V ∧ t x ≠ ⊥})
    (hres : ∀ i, EqOn (φ i) t (V ∩ W i))
    (hdiff : ∀ i j, ∀ x ∈ W i ∩ W j, DiffAt (φ i) (φ j) x)
    (hmodel : ∀ i, ∀ x ∈ W i, WeakModelAt n (φ i) x)
    (hlev : ∀ i, ∀ x ∈ W i, UpperLeviAt b p (2*c) (φ i) x) :
    ∃ (D : Set X) (u : X → WithBot ℝ), IsOpen D ∧ V ⊆ D ∧ D ⊆ ⋃ i, W i ∧
      EqOn u t V ∧ ContinuousOn u D ∧
      (∀ i, ∀ x ∈ D ∩ W i, DiffAt u (φ i) x ∧ (u x = ⊥ ↔ φ i x = ⊥)) ∧
      ∀ x ∈ D, WeakModelAt n u x ∧ UpperLeviAt b p c u x :=
  richberg_models hb hc hopen hclosed hsub hcover hdense hres hdiff hmodel hlev

end KAWA.CT
