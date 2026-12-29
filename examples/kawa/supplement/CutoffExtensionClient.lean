module

import CutoffExtension
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter Cutoff LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff Classical

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 4800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K U : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K (α : ℝ))


variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ,(Fin n → ℂ)) ω X]
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

assert_no_sorry KAWA.exists_cutoff_extension
#print axioms KAWA.exists_cutoff_extension

example (L : EU ≃L[ℝ] V)
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1) :
    ∀ (a : Chart n X) (z : EU) (r b τ : ℝ≥0),
      0 < r → r < b → b ≤ 1 → 0 < τ → τ ≤ 1 →
      MapsTo L (Metric.closedBall z (b : ℝ)) a.val.target →
      ∀ χ : EU → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball z (r : ℝ) →
      ∀ H B : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : ℝ≥0, ∀ u : ℝ → EU → ℝ, u 0 = 0 →
        IsParabolicC2On (cylinder z b τ) u →
        eParabolicC2HolderGaugeOn α (cylinder z b τ) u ≤ ↑(H * F) →
        Controlled α (B * F) (cylinder z r τ) (lower u) →
        ∃ v : ↥D, ‖v‖ ≤ C * F ∧
        (∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∈ a.val.source,
          potentialValue v (x,t) = χ (L.symm (a.val x)) * u t (L.symm (a.val x))) ∧
        ∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0 :=
  exists_cutoff_extension L hU hK hc ha hl

end KAWA
