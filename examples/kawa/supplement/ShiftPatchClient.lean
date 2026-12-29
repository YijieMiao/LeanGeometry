module

import ShiftPatch
import Mathlib.Util.AssertNoSorry

/-!
# Applying the scalar patching map to a smooth parameter family
-/

namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal Topology Manifold ContDiff
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024

variable {α : ℝ≥0}

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "J" => (Icc (0 : ℝ) 1)
variable (x : EuclideanSpace ℝ ι) (r : ℝ≥0)
local notation "Q" => cylinder x r 1
local notation "G" => (holderGraph (Prod.fst : Q × Q → Q) Prod.snd
  (fun q ↦ dist (Prod.fst q) (Prod.snd q) ^ (α : ℝ)))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)}
local notation "F" => (chartForcing s e K (α : ℝ))

assert_no_sorry exists_patch_forcing
#print axioms exists_patch_forcing

example (L : EU ≃L[ℝ] V)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ha : 0 < α) (hl : α ≤ 1) (i : ↥s)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {η : EU → ℝ} (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Metric.ball x (r : ℝ)) :
    ∃ T : ↥G →L[ℝ] ↥F, ∀ g : ↥G,
      (∀ z, ∀ hz : z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J,
        (T g).val.1 ((e i).val.symm (L z),t) =
          η z * g.val.1 ⟨parabolicPoint t.val z,t.property,hz⟩) ∧
      ∀ y ∉ ((e i).val.symm ∘ L) '' tsupport η, ∀ t : ↥J, (T g).val.1 (y,t) = 0 :=
  exists_patch_forcing x r L hK ha hl i hm hη hs

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
example (L : EU ≃L[ℝ] V)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (ha : 0 < α) (hl : α ≤ 1) (i : ↥s)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {η : EU → ℝ} (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Metric.ball x (r : ℝ))
    {g : Z → ↥G} {z₀ : Z} (h : ContDiffAt ℝ ∞ g z₀) :
    ∃ f : Z → ↥F, ContDiffAt ℝ ∞ f z₀ ∧
      (∀ p z, ∀ hz : z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J,
        (f p).val.1 ((e i).val.symm (L z),t) =
          η z * (g p).val.1 ⟨parabolicPoint t.val z,t.property,hz⟩) ∧
      ∀ p, ∀ y ∉ ((e i).val.symm ∘ L) '' tsupport η, ∀ t : ↥J, (f p).val.1 (y,t) = 0 := by
  refine (exists_patch_forcing x r L hK ha hl i hm hη hs).elim fun T hT ↦ ?_
  exact ⟨T ∘ g,T.contDiff.contDiffAt.comp z₀ h,fun p ↦ (hT (g p)).1,fun p ↦ (hT (g p)).2⟩

end KAWA.LocalShift
