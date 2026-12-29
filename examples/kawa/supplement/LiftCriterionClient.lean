module

import LiftCriterion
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
set_option maxHeartbeats 3200000

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K U : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K (α : ℝ))


variable [DecidableEq ι] [Nonempty ι] [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ,(Fin n → ℂ)) ω X]
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

assert_no_sorry KAWA.SmoothMetricFamily.exists_heat_equiv_of_extension

example (L : EU ≃L[ℝ] V)
    (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (ha : 0 < α) (hl : α < 1)
    (hlift : ∀ (a : Chart n X) (z : EU) (r b τ : ℝ≥0),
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
        ∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0) :
    ∃ F : ↥D ≃L[ℝ] ↥G, ∀ u (p : P), (F u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p :=
  hw.exists_heat_equiv_of_extension L hS hp hK hc ho hk ha hl hlift

-- Solve using the isomorphism, with arbitrary initial forcing.
example (L : EU ≃L[ℝ] V)
    (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (ha : 0 < α) (hl : α < 1)
    (hlift : ∀ (a : Chart n X) (z : EU) (r b τ : ℝ≥0),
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
        ∀ t ∈ Icc (0 : ℝ) (↑(τ/2 : ℝ≥0) : ℝ), ∀ x ∉ a.val.source, potentialValue v (x,t) = 0) (f : ↥G) :
    ∃ u : ↥D, ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (π p) :=
  (hw.exists_heat_equiv_of_extension L hS hp hK hc ho hk ha hl hlift).elim fun F hF ↦
    ⟨F.symm f, fun p ↦ (hF _ p).symm.trans
      (congrArg (fun b : ↥G ↦ b.val.1 (π p)) (F.apply_symm_apply f))⟩

end KAWA
