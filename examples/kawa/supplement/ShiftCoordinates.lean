module

public import MoveHolderPatch
public import LeanGeometry.KahlerRicciFlow.DomainRealization
public import JetTransfer
import all JetTransfer
import all LeanGeometry.KahlerRicciFlow.DomainRealization
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Real-coordinate translations for the potential equation

The inverse action on a chart is determined by the first and second real
derivatives on the unshifted Euclidean ball. Transporting this jet through
the fixed real coordinate equivalence gives the complex Levi matrix at
the moved point.
-/

public section
namespace KAWA.LocalShift
open Set Filter KAWA.Cutoff
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "D" => (EU →L[ℝ] ℝ)
local notation "H" => (EU →L[ℝ] (EU →L[ℝ] ℝ))

/-- Levi projection of the real gradient and Hessian in fixed coordinates. -/
noncomputable def leviJet (L : EU ≃L[ℝ] V) : (D × H) →L[ℝ] M :=
  ((leviCLM n).comp (pullJet L)).comp (ContinuousLinearMap.snd ℝ D H)

/-- The Levi projection computes the original complex Hessian even
for a real linear coordinate change, with no complex linearity assumption. -/
theorem leviJet_comp (L : EU ≃L[ℝ] V) (w : V → ℝ) (z : EU) :
    leviJet L (fderiv ℝ (w ∘ L) z, fderiv ℝ (fderiv ℝ (w ∘ L)) z) =
      leviMatrix (fderiv ℝ (fderiv ℝ w) (L z)) := by
  have he : (w ∘ L) ∘ L.symm = w := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,L.apply_symm_apply]
  have h := pullJet_hessian L (w ∘ L) z
  rw [he] at h
  exact congrArg leviMatrix h

private theorem chart_C2 (L : EU ≃L[ℝ] V) (w : V → ℝ) (z : EU)
    (h : ContDiffAt ℝ 2 (w ∘ L) z) : ContDiffAt ℝ 2 w (L z) := by
  have hh : ContDiffAt ℝ 2 (w ∘ L) (L.symm (L z)) := by
    rwa [L.symm_apply_apply]
  have he : (w ∘ L) ∘ L.symm = w := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,L.apply_symm_apply]
  exact he ▸ hh.comp (L z) L.symm.contDiff.contDiffAt

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [T2Space X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "J" => (Icc (0 : ℝ) 1)

/-- One small parameter neighborhood works for every graph variation,
every time and the whole measuring ball. Both global maps agree locally
with the identity off the image of the spatial support. -/
theorem eventually_coordinate_translation (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) (hK : K i ⊆ (e i).val.target) (x : EU) (r : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) :
    ∀ᶠ a in 𝓝 (0 : EU), ∃ G : X ≃ₜ X,
      (∀ y ∉ ((e i).val.symm ∘ L) '' tsupport χ, (G : X → X) =ᶠ[𝓝 y] id ∧
        (G.symm : X → X) =ᶠ[𝓝 y] id) ∧
      ∀ z ∈ Metric.closedBall x (r : ℝ), shift χ a z ∈ Metric.closedBall x (r : ℝ) ∧
        G ((e i).val.symm (L z)) = (e i).val.symm (L (shift χ a z)) ∧
        ∀ α : ℝ, ∀ v : ↥(potentialDomain s e K U α), ∀ t ∈ J,
          let f := fun y ↦ potentialValue v (y,t)
          let w := f ∘ (e i).val.symm ∘ L
          ContDiffAt ℝ 2 (f ∘ G.symm ∘ (e i).val.symm) (L (shift χ a z)) ∧
            chartLevi (f ∘ G.symm) (e i) (L (shift χ a z)) =
              leviJet L (recover χ a z (fderiv ℝ w z, fderiv ℝ (fderiv ℝ w) z)) := by

  let c := (e i).val.transHomeomorph L.symm.toHomeomorph
  have hr := hs.trans Metric.ball_subset_closedBall
  have ht : Metric.closedBall x (r : ℝ) ⊆ c.target := fun _ hz ↦ hK (hm hz)
  have hχ : HasCompactSupport χ :=
    (isCompact_closedBall x (r : ℝ)).of_isClosed_subset (isClosed_tsupport χ) hr
  filter_upwards [eventually_global_translation c hc hχ hb (hr.trans ht),
    eventually_local_translation hc hχ hb] with a hG hg
  obtain ⟨G,hId,hglo⟩ := hG
  obtain ⟨g,hg,_,_,_,_,hB,_⟩ := hg
  refine ⟨G,hId,?_⟩
  intro z hz
  have he : g z = shift χ a z := hg z
  have h := hglo z (ht hz)
  refine ⟨he ▸ (hB _ hr).mapsTo hz,h.2.1,?_⟩
  intro α v t htime f w
  have hv : ContDiffAt ℝ 2 (f ∘ (e i).val.symm) (L z) :=
    (spatial_spec ho v i ⟨t,htime⟩ _ (hk i (hm hz))).1
  let F := f ∘ G.symm ∘ (e i).val.symm
  have hF := h.2.2 f (hv.comp z L.contDiff.contDiffAt)
  refine ⟨chart_C2 L F _ hF.1,?_⟩
  exact (leviJet_comp L F (shift χ a z)).symm.trans (congrArg (leviJet L) hF.2.symm)

end KAWA.LocalShift
