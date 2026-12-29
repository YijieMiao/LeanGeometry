module

import ShiftCoordinates
import Mathlib.Util.AssertNoSorry

/-!
# Tests at zero shift and at the center of the moving chart
-/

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

assert_no_sorry leviJet
assert_no_sorry leviJet_comp
assert_no_sorry eventually_coordinate_translation
#print axioms leviJet
#print axioms leviJet_comp
#print axioms eventually_coordinate_translation

noncomputable example (L : EU ≃L[ℝ] V) : (D × H) →L[ℝ] M := leviJet L

example (L : EU ≃L[ℝ] V) (w : V → ℝ) (z : EU) :
    leviJet L (fderiv ℝ (w ∘ L) z, fderiv ℝ (fderiv ℝ (w ∘ L)) z) =
      leviMatrix (fderiv ℝ (fderiv ℝ w) (L z)) :=
  leviJet_comp L w z

example (L : EU ≃L[ℝ] V) (χ : EU → ℝ) (w : V → ℝ) (z : EU) :
    leviJet L (recover χ 0 z (fderiv ℝ (w ∘ L) z, fderiv ℝ (fderiv ℝ (w ∘ L)) z)) =
      leviMatrix (fderiv ℝ (fderiv ℝ w) (L z)) := by
  rw [recover_zero]
  exact leviJet_comp L w z

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [T2Space X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "J" => (Icc (0 : ℝ) 1)

example (L : EU ≃L[ℝ] V)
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
              leviJet L (recover χ a z (fderiv ℝ w z, fderiv ℝ (fderiv ℝ w) z)) :=
  eventually_coordinate_translation L ho hk i hK x r hm hc hb hs

example (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (i : ↥s) (hK : K i ⊆ (e i).val.target) (x : EU) (r : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) (hx : χ x = 1) :
    ∀ᶠ a in 𝓝 (0 : EU), ∃ G : X ≃ₜ X,
      G ((e i).val.symm (L x)) = (e i).val.symm (L x + L a) ∧
      L x + L a ∈ K i ∧
      ∀ α : ℝ, ∀ v : ↥(potentialDomain s e K U α), ∀ t ∈ J,
        let f := fun y ↦ potentialValue v (y,t)
        let w := f ∘ (e i).val.symm ∘ L
        chartLevi (f ∘ G.symm) (e i) (L x + L a) =
          leviJet L (recover χ a x (fderiv ℝ w x, fderiv ℝ (fderiv ℝ w) x)) := by
  filter_upwards [eventually_coordinate_translation L ho hk i hK x r hm hc hb hs] with a h
  refine h.elim fun G hG ↦ ?_
  have Hx := hG.2 x (Metric.mem_closedBall_self r.coe_nonneg)
  have he : L x + L a = L (shift χ a x) := by rw [shift,hx,one_smul,map_add]
  rw [he]
  exact ⟨G,Hx.2.1,hm Hx.1,fun α v t ht ↦ (Hx.2.2 α v t ht).2⟩

end KAWA.LocalShift
