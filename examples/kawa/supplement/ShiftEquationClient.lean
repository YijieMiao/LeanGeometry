module

import ShiftEquation
import Mathlib.Util.AssertNoSorry

/-!
# Testing the smooth local equation and center comparison
-/

namespace KAWA.LocalShift
open Set Filter Matrix LeanGeometry KAWA.Cutoff
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise ComplexOrder Manifold
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
local notation "P" => ChartPoints s K
local notation "H" => (chartForcing s e K (α : ℝ))

variable (x : EuclideanSpace ℝ ι) (r : ℝ≥0)
local notation "Q" => cylinder x r 1
local notation "G" => (holderGraph (Prod.fst : Q × Q → Q) Prod.snd
  (fun q ↦ dist (Prod.fst q) (Prod.snd q) ^ (α : ℝ)))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

assert_no_sorry exists_shift_equation
#print axioms exists_shift_equation

example (L : EU ≃L[ℝ] V)
    (ha : 0 < α) (hl : α ≤ 1) (ho : ∀ j, IsOpen (U j)) (hk : ∀ j, K j ⊆ U j)
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ j ∈ s, y ∈ (e j).val.source ∧ (e j).val y ∈ interior (K j))
    (i : ↥s) (hm : MapsTo L (Metric.closedBall x (r : ℝ)) (K i))
    {χ η : EU → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : ∀ z, χ z ∈ J)
    (hs : tsupport χ ⊆ Metric.ball x (r : ℝ)) (hx : χ x = 1)
    (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Metric.ball x (r : ℝ))
    (hη₁ : ∀ z ∈ tsupport χ, η z = 1)
    (g : ℝ → ↥(closedForms n X)) (hp : ∀ t ∈ J, IsKahler (g t))
    (Y : X × ↥J → ℝ) (u : ↥D) (F : ↥D → ↥H) (hF : ContDiffAt ℝ ∞ F u)
    (hFv : ∀ᶠ v in 𝓝 u, ∀ p : P,
      let A := metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
      let B := A + chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
      B.PosDef ∧ (F v).val.1 (chartPoint e p) =
        v.val.2.1.val.1 (chartPoint e p) - Real.log (B.det.re / A.det.re))
    (hFu : ∀ p, (F u).val.1 p = Y p)
    (R : EU × ↥D → ↥G) (hR : ContDiffAt ℝ ∞ R (0,u))
    (hRv : ∀ᶠ y in 𝓝 ((0 : EU),u), ∀ p : ↥Q,
      let z := p.val.space
      let t := p.val.time
      let A := movingMatrix L (e i) g χ y.1 t z
      let B := A + movingLevi L (e i) χ y.1 y.2 t z
      B.PosDef ∧ (R y).val.1 p = Real.log (B.det.re / A.det.re) +
        Y ((e i).val.symm (L (shift χ y.1 z)),⟨t,p.property.1⟩)) :
    ∃ Φ : EU × ↥D → ↥H, ContDiffAt ℝ ∞ Φ (0,u) ∧
      (∀ v, Φ (0,v) = F v) ∧ ∀ᶠ y in 𝓝 ((0 : EU),u), Φ y = F u →
        ∀ t ∈ Ico (0 : ℝ) 1, potentialValue y.2 ((e i).val.symm (L x),t) =
          potentialValue u ((e i).val.symm (L (x + y.1)),t) :=
  exists_shift_equation x r L ha hl ho hk hK hcov i hm hc hb hs hx hη hηs hη₁ g hp Y u F hF hFv hFu R hR hRv

end KAWA.LocalShift
