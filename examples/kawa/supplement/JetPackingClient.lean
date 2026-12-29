module

import JetPacking
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Cutoff
open Set Filter LeanGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff BoundedContinuousFunction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {X : Type*} {s : Finset X}
    {K U : X → Set (Fin n → ℂ)} {α τ : ℝ≥0}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "P" => ChartPoints s K
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "H" => (chartPieces s K (α : ℝ))
local notation "D₁" => (V →L[ℝ] ℝ)
local notation "D₂" => (V →L[ℝ] D₁)
variable [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {e : X → Chart n X}
local notation "G" => (chartForcing s e K (α : ℝ))
local notation "D" => (potentialDomain s e K U (α : ℝ))


assert_no_sorry KAWA.Cutoff.exists_graph_of_jets

example
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    {σ : ℝ → ℝ} (hm : MapsTo σ J (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ)
    {B : ℝ} {C : ℝ≥0} (hB : 0 ≤ B)
    (v : ℝ → X → ℝ) (hz : ∀ x, v (σ 0) x = 0) (g : ↥G)
    (ht : ∀ x, ∀ t : ↥J, HasDerivWithinAt (fun r ↦ v (σ r) x) (g.val.1 (x,t)) J t.val)
    (hs : ∀ i : ↥s,
      let f := fun t ↦ v t ∘ (e i).val.symm
      let Q := Icc 0 (τ : ℝ) ×ˢ closure (U i)
      (∀ p ∈ Q, ContDiffAt ℝ 2 (f p.1) p.2) ∧
      ContinuousOn (fun p ↦ fderiv ℝ (f p.1) p.2) Q ∧
      ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ (f p.1)) p.2) Q ∧
      ∀ p ∈ Q, ‖fderiv ℝ (f p.1) p.2‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ ≤ B)
    (ha : ∀ i : ↥s, Controlled α C (parabolicCylinder (Icc 0 (τ : ℝ)) (K i))
      (fun p ↦ chartLevi (v p.time) (e i) p.space)) :
    ∃ u : ↥D, ‖u‖ ≤ max ‖g‖ (max B C) ∧
      ∀ t ∈ J, ∀ x, potentialValue u (x,t) = v (σ t) x :=
  exists_graph_of_jets hc ho hk hm hl hB v hz g ht hs ha

end KAWA.Cutoff
