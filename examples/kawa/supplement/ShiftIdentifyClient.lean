module

import ShiftIdentify
import Mathlib.Util.AssertNoSorry

/-!
# Pulling the center identity back to complex chart parameters
-/

namespace KAWA.LocalShift
open Set Filter Matrix
open scoped ContDiff Topology NNReal ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => (Icc (0 : ℝ) 1)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K

assert_no_sorry eventually_center_eq
#print axioms eventually_center_eq

example (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ j, K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (i : ↥s) (x : EU) (r : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) (hx : χ x = 1)
    (u : ↥D) (A : P → M) (Y : X × ↥J → ℝ)
    (hu : ∀ p : P,
      let H := chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2
      (A p).PosDef ∧ (A p + H).PosDef ∧
        u.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p)) :
    ∀ᶠ a in 𝓝 (0 : EU), ∀ v : ↥D,
      (∀ z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J, ∀ hz : L (shift χ a z) ∈ K i,
        let p : P := ⟨i,⟨(t.val,L (shift χ a z)),t.property,hz⟩⟩
        let w := (fun y ↦ potentialValue v (y,t.val)) ∘ (e i).val.symm ∘ L
        let B := A p + leviJet L (recover χ a z (fderiv ℝ w z,fderiv ℝ (fderiv ℝ w) z))
        B.PosDef ∧ v.val.2.1.val.1 ((e i).val.symm (L z),t) -
          Real.log (B.det.re / (A p).det.re) = Y (chartPoint e p)) →
      (∀ p : P, (chartPoint e p).1 ∉ ((e i).val.symm ∘ L) '' tsupport χ →
        let H := chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
        (A p + H).PosDef ∧ v.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p)) →
      ∀ t ∈ Ico (0 : ℝ) 1, potentialValue v ((e i).val.symm (L x),t) =
        potentialValue u ((e i).val.symm (L (x+a)),t) :=
  eventually_center_eq L ho hk hK hcov i x r hm hc hb hs hx u A Y hu

example (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hK : ∀ j, K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))
    (i : ↥s) (x : EU) (r : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) (hx : χ x = 1)
    (u : ↥D) (A : P → M) (Y : X × ↥J → ℝ)
    (hu : ∀ p : P,
      let H := chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2
      (A p).PosDef ∧ (A p + H).PosDef ∧
        u.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p))
    (b : EU → ↥D)
    (he : ∀ᶠ a in 𝓝 (0 : EU),
      let v := b a
      (∀ z ∈ Metric.closedBall x (r : ℝ), ∀ t : ↥J, ∀ hz : L (shift χ a z) ∈ K i,
        let p : P := ⟨i,⟨(t.val,L (shift χ a z)),t.property,hz⟩⟩
        let w := (fun y ↦ potentialValue v (y,t.val)) ∘ (e i).val.symm ∘ L
        let B := A p + leviJet L (recover χ a z (fderiv ℝ w z,fderiv ℝ (fderiv ℝ w) z))
        B.PosDef ∧ v.val.2.1.val.1 ((e i).val.symm (L z),t) -
          Real.log (B.det.re / (A p).det.re) = Y (chartPoint e p)) ∧
      (∀ p : P, (chartPoint e p).1 ∉ ((e i).val.symm ∘ L) '' tsupport χ →
        let H := chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
        (A p + H).PosDef ∧ v.val.2.1.val.1 (chartPoint e p) -
          Real.log ((A p + H).det.re / (A p).det.re) = Y (chartPoint e p)))
    {T : ℝ} (hT : T < 1) :
    ∀ᶠ q in 𝓝 (0 : V), ∀ t : ↥(Icc (0 : ℝ) T),
      potentialValue (b (L.symm q)) ((e i).val.symm (L x),t.val) =
        potentialValue u ((e i).val.symm (L x + q),t.val) := by
  have h := eventually_center_eq L ho hk hK hcov i x r hm hc hb hs hx u A Y hu
  have hL : Tendsto L.symm (𝓝 0) (𝓝 0) :=
    L.symm.continuous.tendsto' _ _ (map_zero L.symm)
  filter_upwards [hL.eventually (h.and he)] with q hq
  intro t
  have ht : t.val ∈ Ico (0 : ℝ) 1 := ⟨t.property.1,t.property.2.trans_lt hT⟩
  have hqt := hq.1 (b (L.symm q)) hq.2.1 hq.2.2 t.val ht
  rw [map_add,L.apply_symm_apply] at hqt
  exact hqt

end KAWA.LocalShift
