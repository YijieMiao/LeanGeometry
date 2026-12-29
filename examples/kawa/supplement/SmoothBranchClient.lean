module

import SmoothBranch
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped ComplexOrder Matrix.Norms.Elementwise NNReal Topology Manifold ContDiff

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 3000000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "J" => (Icc (0 : ℝ) 1)
local notation "V" => (Fin n → ℂ)
local notation "G" => (chartForcing s e K α)
local notation "D" => (potentialDomain s e K U α)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := α))

assert_no_sorry KAWA.SmoothMetricFamily.exists_regular_branch
#print axioms KAWA.SmoothMetricFamily.exists_regular_branch

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1)
    {H : X × ℝ → ℝ} (hH : SmoothScalarFamily (n := n) H S) (h0 : ∀ x, H (x,0) = 0) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ (F : ↥D → ↥G) (L : ↥D ≃L[ℝ] ↥G),
      (∀ u (p : P), (L u).val.1 (π p) = chartHeat A u p) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ u : ↥D,
        ContDiffAt ℝ ∞ F u ∧
        (∀ z, ‖L.symm (fderiv ℝ F u z) - z‖ ≤ (1/2 : ℝ) * ‖z‖) ∧
        (∀ᶠ v in 𝓝 u, ∀ p : P, (A p + chartLevi (fun x ↦ potentialValue v (x,p.2.val.1)) (e p.1) p.2.val.2).PosDef ∧
          (F v).val.1 (π p) = (T v).val.1 (π p) -
            Real.log ((A p + chartLevi (fun x ↦ potentialValue v (x,p.2.val.1)) (e p.1) p.2.val.2).det.re / (A p).det.re)) ∧
        (∀ p : X × ↥J, (F u).val.1 p =
          rightTimeShift ε (fun t ↦ H (p.1,t)) p.2 - H (p.1,p.2)) ∧
        ∀ p : P, p.2.val.1 ≤ ε →
          H ((π p).1,p.2.val.1) + (T u).val.1 (π p) =
            Real.log ((A p + chartLevi (fun x ↦ potentialValue u (x,p.2.val.1)) (e p.1) p.2.val.2).det.re / (A p).det.re) :=
  hw.exists_regular_branch hS hp hU hK hc ha hl hH h0

end KAWA
