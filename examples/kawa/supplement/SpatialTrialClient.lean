module

import SpatialTrial
import Mathlib.Util.AssertNoSorry

/-!
# Closed-interval use of the localized shifts
-/

namespace KAWA.LocalShift
open Set Filter LeanGeometry KAWA.Cutoff Matrix
open scoped NNReal Topology ContDiff Matrix.Norms.Elementwise ComplexOrder Manifold
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) 1
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
variable {S ε T : ℝ}
  {g : ℝ → ↥(closedForms n X)} {H : X × ℝ → ℝ}

variable [Nonempty ι] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "Z" => (chartForcing s e K (α : ℝ))

assert_no_sorry LeanGeometry.holderGraph.exists_smooth_of_uniform_bounds
#print axioms LeanGeometry.holderGraph.exists_smooth_of_uniform_bounds
assert_no_sorry LeanGeometry.holderGraph.exists_smooth_operator
#print axioms LeanGeometry.holderGraph.exists_smooth_operator
assert_no_sorry LeanGeometry.exists_smooth_residual_branch
#print axioms LeanGeometry.exists_smooth_residual_branch
assert_no_sorry exists_smooth_recovery
#print axioms exists_smooth_recovery
assert_no_sorry exists_smooth_chart_recovery
#print axioms exists_smooth_chart_recovery
assert_no_sorry movingMatrix
#print axioms movingMatrix
assert_no_sorry movingLevi
#print axioms movingLevi
assert_no_sorry movingLevi_zero
#print axioms movingLevi_zero
assert_no_sorry movingLevi_off
#print axioms movingLevi_off
assert_no_sorry movingMatrix_zero
#print axioms movingMatrix_zero
assert_no_sorry shift_off
#print axioms shift_off
assert_no_sorry exists_moving_rhs
#print axioms exists_moving_rhs
assert_no_sorry exists_shift_pair
#print axioms exists_shift_pair
assert_no_sorry exists_localized_shift
#print axioms exists_localized_shift
assert_no_sorry smooth_trial_spatial_jets
#print axioms smooth_trial_spatial_jets

example (L : EU ≃L[ℝ] V)
    (ha : 0 < α) (hl : α < 1) (ho : ∀ j, IsOpen (U j)) (hk : ∀ j, K j ⊆ U j)
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).val.target)
    (hcov : ∀ y, ∃ j ∈ s, y ∈ (e j).val.source ∧ (e j).val y ∈ interior (K j))
    (hS : 1 < S) (he : 0 ≤ ε)
    (hg : SmoothMetricFamily g S) (hp : ∀ t ∈ J, IsKahler (g t))
    (hH : SmoothScalarFamily (n := n) H S) (h₀ : ∀ y, H (y,0) = 0)
    (u : ↥D) (F : ↥D → ↥Z) (D₀ : ↥D ≃L[ℝ] ↥Z)
    (hF : ContDiffAt ℝ ∞ F u)
    (hd : ∀ z, ‖D₀.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖)
    (hFv : ∀ᶠ v in 𝓝 u, ∀ p : ChartPoints s K,
      let A := metricMatrix (g p.2.val.1) (e p.1) p.2.val.2
      let B := A + chartLevi (fun y ↦ potentialValue v (y,p.2.val.1)) (e p.1) p.2.val.2
      B.PosDef ∧ (F v).val.1 (chartPoint e p) =
        v.val.2.1.val.1 (chartPoint e p) - Real.log (B.det.re / A.det.re))
    (hFu : ∀ p : X × ↥J, (F u).val.1 p =
      rightTimeShift ε (fun t => H (p.1,t)) p.2 - H (p.1,p.2))
    (hT : T < 1) :
    ∀ i ∈ s,
      let v := fun p : V × ℝ ↦ potentialValue u ((e i).val.symm p.1, p.2)
      (∀ p ∈ interior (K i) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (fun y ↦ v (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : V × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ v (y, p.2)) p.1)
        (interior (K i) ×ˢ Icc 0 T) :=
  smooth_trial_spatial_jets L ha hl ho hk hK hcov hS he hg hp hH h₀ u F D₀ hF hd hFv hFu hT

end KAWA.LocalShift
