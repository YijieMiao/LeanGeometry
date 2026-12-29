module

import ECompactPoles
import Mathlib.Util.AssertNoSorry

/-! # Public tests for ECompactPoles -/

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

example [PreconnectedSpace X] (hp : IsKahler p)
    {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    (h : ∀ x ∈ K, ∃ (t : ℝ) (u : X → WithBot ℝ), 0 < t ∧
      Yau.RepresentsCurrent hp α t u ∧ (∀ y, LogModelAt n u y) ∧ u x ≠ ⊥) :
    ∃ (c : ℝ) (w : X → WithBot ℝ), 0 < c ∧ UpperSemicontinuous w ∧
      (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥) ∧
      (∀ x ∈ K, w x ≠ ⊥) ∧ IsAnalyticSubvariety Q {x | w x = ⊥} ∧
      (∀ x, w x ≠ ⊥ → ContinuousAt w x ∧
        ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (w y).unbotD 0) x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → w (e.val.symm z) ≠ ⊥ →
        c • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (w y).unbotD 0) ∘ e.val.symm)) z) :=
  compact_regular_barrier hp hk hne h

example [ConnectedSpace X] (hp : IsKahler p)
    (h : ∀ x : X, ∃ (t : ℝ) (u : X → WithBot ℝ), 0 < t ∧
      Yau.RepresentsCurrent hp α t u ∧ (∀ y, LogModelAt n u y) ∧ u x ≠ ⊥) :
    ∃ g : FunR, IsKahler (α + ddC n X g) ∧ classOf n X (α + ddC n X g) = classOf n X α :=
  kahler_of_pointwise_currents hp h

-- On an arbitrary compact set covered by the regular branches the
-- constructed potential is finite. In the presence of resolutions
-- no numerical null point can belong to this compact set.
example [PreconnectedSpace X] (hp : IsKahler p)
    {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    (h : ∀ x ∈ K, ∃ (t : ℝ) (u : X → WithBot ℝ), 0 < t ∧
      Yau.RepresentsCurrent hp α t u ∧ (∀ y, LogModelAt n u y) ∧ u x ≠ ⊥)
    (ha : IsNef n X (classOf n X α)) (hr : HasModifications n X) :
    Disjoint K (integralNull α) := by
  obtain ⟨_,_,ht,hu,_,hf,_,hs,hl⟩ := compact_regular_barrier hp hk hne h
  exact Set.disjoint_left.mpr fun x hx hn ↦ hf x hx
    (integralNull_subset_poles hp ha hu hs ht hl hr hn)

example [ConnectedSpace X] (hp : IsKahler p)
    (h : ∀ x : X, ∃ (t : ℝ) (u : X → WithBot ℝ), 0 < t ∧
      Yau.RepresentsCurrent hp α t u ∧ (∀ y, LogModelAt n u y) ∧ u x ≠ ⊥) :
    classOf n X α ∈ kahlerCone n X := by
  obtain ⟨g,hg,he⟩ := kahler_of_pointwise_currents hp h
  exact ⟨_,hg,he⟩

assert_no_sorry KAWA.CT.compact_regular_barrier
#print axioms KAWA.CT.compact_regular_barrier
assert_no_sorry KAWA.CT.kahler_of_pointwise_currents
#print axioms KAWA.CT.kahler_of_pointwise_currents

end KAWA.CT
