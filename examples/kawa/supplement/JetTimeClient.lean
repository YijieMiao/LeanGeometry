module

import JetTime
import Mathlib.Util.AssertNoSorry

assert_no_sorry KAWA.Cutoff.exists_cutoff_time_forcing
#print axioms KAWA.Cutoff.exists_cutoff_time_forcing

noncomputable section
namespace KAWA.Cutoff
open Set LeanGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Topology Manifold ContDiff Classical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (L : EU ≃L[ℝ] V) (s : Finset X)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) (ha : 0 < α) (hl : α < 1)
    (a : Chart n X) (z : EU) (r b τ : ℝ≥0) (_hr : 0 < r) (hrb : r < b) (_hb : b ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : MapsTo L (Metric.closedBall z (b : ℝ)) a.val.target)
    (χ : EU → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Metric.ball z (r : ℝ))
    (H B : ℝ≥0) :
    ∃ σ : ℝ → ℝ, MapsTo σ J (Icc 0 (τ : ℝ)) ∧
      EqOn σ id (Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) ∧ LipschitzWith 1 σ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ≥0, ∀ u : ℝ → EU → ℝ, u 0 = 0 →
        IsParabolicC2On (cylinder z b τ) u →
        eParabolicC2HolderGaugeOn α (cylinder z b τ) u ≤ ↑(H * F) →
        Controlled α (B * F) (cylinder z r τ) (lower u) →
        ∀ v : ℝ → X → ℝ,
          (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∈ a.val.source,
            v t y = χ (L.symm (a.val y)) * u t (L.symm (a.val y))) →
          (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∉ a.val.source, v t y = 0) →
          ∃ g : ↥(chartForcing s e K (α : ℝ)), ‖g‖ ≤ C * F ∧ ∀ x, ∀ t : ↥J,
            HasDerivWithinAt (fun r ↦ v (σ r) x) (g.val.1 (x,t)) J t.val :=
  exists_cutoff_time_forcing L s hK ha hl a z r b τ _hr hrb _hb hτ hτ1 hm χ hχ hs H B

-- Test the actual clipped time representatives used by potentialDomain.
example (L : EU ≃L[ℝ] V) (s : Finset X)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) (ha : 0 < α) (hl : α < 1)
    (a : Chart n X) (z : EU) (r b τ : ℝ≥0) (_hr : 0 < r) (hrb : r < b) (_hb : b ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : MapsTo L (Metric.closedBall z (b : ℝ)) a.val.target)
    (χ : EU → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Metric.ball z (r : ℝ))
    (H B : ℝ≥0) :

    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ≥0, ∀ u : ℝ → EU → ℝ, u 0 = 0 →
      IsParabolicC2On (cylinder z b τ) u →
      eParabolicC2HolderGaugeOn α (cylinder z b τ) u ≤ ↑(H * F) →
      Controlled α (B * F) (cylinder z r τ) (lower u) →
      ∀ v : ℝ → X → ℝ,
        (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∈ a.val.source,
          v t y = χ (L.symm (a.val y)) * u t (L.symm (a.val y))) →
        (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∉ a.val.source, v t y = 0) →
        ∃ w : X × ↥J → ℝ, ∃ g : ↥(chartForcing s e K (α : ℝ)), ‖g‖ ≤ C * F ∧
          (∀ x, ∀ t : ↥J, t.val ≤ (↑(τ/2 : ℝ≥0) : ℝ) → w (x,t) = v t.val x) ∧
          ∀ x, w (x,projIcc 0 1 zero_le_one 0) = 0 ∧
            ∀ t : ↥J, HasDerivWithinAt (fun r ↦ w (x,projIcc 0 1 zero_le_one r))
              (g.val.1 (x,t)) J t.val := by
  obtain ⟨σ,_,he,_,C,hC,h⟩ :=
    exists_cutoff_time_forcing L s hK ha hl a z r b τ _hr hrb _hb hτ hτ1 hm χ hχ hs H B
  refine ⟨C,hC,?_⟩
  intro F u hu hr' hg hb' v hv hz
  obtain ⟨g,hg',hd⟩ := h F u hu hr' hg hb' v hv hz
  refine ⟨fun p ↦ v (σ p.2.val) p.1,g,hg',?_,?_⟩
  · exact fun x t ht ↦ congrArg (fun r ↦ v r x) (he ⟨t.property.1,ht⟩)
  · intro x
    constructor
    · have h0 : (0 : ℝ) ∈ Icc 0 (τ : ℝ) := ⟨le_rfl, τ.coe_nonneg⟩
      have he0 : σ 0 = 0 := he ⟨le_rfl,(τ/2 : ℝ≥0).coe_nonneg⟩
      rw [projIcc_of_mem _ (show (0 : ℝ) ∈ J by simp)]
      change v (σ 0) x = 0
      rw [he0]
      by_cases hx : x ∈ a.val.source
      · simp only [hv 0 h0 x hx,hu,Pi.zero_apply,mul_zero]
      · exact hz 0 h0 x hx
    · intro t
      exact (hd x t).congr
        (fun _ ht ↦ by rw [projIcc_of_mem _ ht]) (by rw [projIcc_of_mem _ t.property])

end KAWA.Cutoff
