module

public import JetReal
import Mathlib.Util.AssertNoSorry

/-!
# Real jet client

This checks the statement with the norm constant chosen before the time
horizon, then packages the two derivatives as a single bounded continuous
field on the measured patch with a supremum norm estimate.
-/

public section
namespace KAWA.JetRealClient

open Set KAWA.Cutoff
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Manifold ContDiff BoundedContinuousFunction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {α : ℝ≥0}

local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "Grad" => (V →L[ℝ] ℝ)

example (F : EU ≃L[ℝ] V) (z : EU) (R : ℝ≥0) (j i : Chart n X)
    {K : Set V} (hk : IsCompact K) (he : K ⊆ i.val.target)
    (hm : MapsTo F (Metric.closedBall z (R : ℝ)) j.val.target)
    {φ : EU → ℝ} (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Metric.ball z R)
    (ha : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ≤ (1 : ℝ≥0), ∀ A B : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder z R T) u →
      eParabolicC2HolderGaugeOn α (cylinder z R T) u ≤ A →
      Controlled α B (cylinder z R T) (lower u) →
      ∀ w : ℝ → X → ℝ,
        (∀ s ∈ Icc 0 (T : ℝ), ∀ y ∈ j.val.source,
          w s y = φ (F.symm (j.val y)) * u s (F.symm (j.val y))) →
        (∀ s ∈ Icc 0 (T : ℝ), ∀ y ∉ j.val.source, w s y = 0) →
        let f := fun s => w s ∘ i.val.symm
        let Q := Icc 0 (T : ℝ) ×ˢ K
        (∀ p ∈ Q, ContDiffAt ℝ 2 (f p.1) p.2) ∧
        ContinuousOn (fun p => fderiv ℝ (f p.1) p.2) Q ∧
        ContinuousOn (fun p => fderiv ℝ (fderiv ℝ (f p.1)) p.2) Q ∧
        ∀ p ∈ Q, ‖fderiv ℝ (f p.1) p.2‖ ≤ M * ((A : ℝ) + B) ∧
          ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ ≤ M * ((A : ℝ) + B) :=
  exists_cutoff_real_jets F z R j i hk he hm hf hs ha

/-- Pack the derivative pair in the supremum norm with no dependence
of the norm constant on the time interval or the local solution. -/
theorem cutoff_real_bounded_field (F : EU ≃L[ℝ] V) (z : EU) (R : ℝ≥0) (j i : Chart n X)
    {K : Set V} (hk : IsCompact K) (he : K ⊆ i.val.target)
    (hm : MapsTo F (Metric.closedBall z (R : ℝ)) j.val.target)
    {φ : EU → ℝ} (hf : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Metric.ball z R)
    (ha : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ≤ (1 : ℝ≥0), ∀ A B : ℝ≥0, ∀ u : ℝ → EU → ℝ,
      IsParabolicC2On (cylinder z R T) u →
      eParabolicC2HolderGaugeOn α (cylinder z R T) u ≤ A →
      Controlled α B (cylinder z R T) (lower u) →
      ∀ w : ℝ → X → ℝ,
        (∀ s ∈ Icc 0 (T : ℝ), ∀ y ∈ j.val.source,
          w s y = φ (F.symm (j.val y)) * u s (F.symm (j.val y))) →
        (∀ s ∈ Icc 0 (T : ℝ), ∀ y ∉ j.val.source, w s y = 0) →
        let Q := Icc 0 (T : ℝ) ×ˢ K
        ∃ g : ↥Q →ᵇ (Grad × (V →L[ℝ] Grad)),
          ‖g‖ ≤ M * ((A : ℝ) + B) ∧ ∀ p : ↥Q,
          let h := w p.val.1 ∘ i.val.symm
          g p = (fderiv ℝ h p.val.2, fderiv ℝ (fderiv ℝ h) p.val.2) := by
  obtain ⟨M, hM, h⟩ := exists_cutoff_real_jets F z R j i hk he hm hf hs ha
  refine ⟨M, hM, ?_⟩
  intro T hT A B u hr hc hd w hw hw' Q
  obtain ⟨_, hg, hh, hn⟩ := h T hT A B u hr hc hd w hw hw'
  let g := fun p : ↥Q =>
    let f := w p.val.1 ∘ i.val.symm
    (fderiv ℝ f p.val.2, fderiv ℝ (fderiv ℝ f) p.val.2)
  have hcont : Continuous g :=
    continuousOn_iff_continuous_domRestrict.mp (hg.prodMk hh)
  have hnorm (p : ↥Q) : ‖g p‖ ≤ M * ((A : ℝ) + B) := by
    rw [Prod.norm_def]
    exact max_le (hn p p.2).1 (hn p p.2).2
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hcont _ hnorm,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hcont
      (mul_nonneg hM (by positivity)) hnorm, fun _ => rfl⟩

assert_no_sorry KAWA.Cutoff.exists_cutoff_real_jets
assert_no_sorry cutoff_real_bounded_field
#print axioms KAWA.Cutoff.exists_cutoff_real_jets
#print axioms cutoff_real_bounded_field

end KAWA.JetRealClient
