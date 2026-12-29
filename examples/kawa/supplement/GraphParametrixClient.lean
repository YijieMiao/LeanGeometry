module

import GraphParametrix
import Mathlib.Util.AssertNoSorry
namespace KAWA
open Set Filter LeanGeometry
open scoped Topology Manifold ContDiff
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1800000

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)


local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
local notation "Z" => (⟨0,by simp⟩ : ↥J)
variable {b : ↥(closedForms n X)}

assert_no_sorry KAWA.surjective_heat_of_initial_interval
assert_no_sorry KAWA.solve_on_initial_interval
assert_no_sorry KAWA.SmoothMetricFamily.exists_heat_equiv_of_short_cutoffs

example
    (hα : 0 < α) (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (T : ↥D →L[ℝ] ↥G) (δ : ℝ)
    {ι : Type*} [Fintype ι] (ρ : ι → X → ℝ) (hρ : ∀ x, ∑ i, ρ i x = 1)
    (C r : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i < 1)
    (hl : ∀ i, ∀ f : ↥G, ∃ u : ↥D, ∃ d : ↥G,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ p : P, p.2.val.1 ≤ δ →
          (T u).val.1 (π p) = ρ i (π p).1 * f.val.1 (π p) + d.val.1 (π p)) :
    ∀ f : ↥G, ∃ u : ↥D, ∀ p : P, p.2.val.1 ≤ δ → (T u).val.1 (π p) = f.val.1 (π p) :=
  solve_on_initial_interval hα hc ho hk T δ ρ hρ C r hC hr hs hl

example (hα : 0 < α) (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (T : ↥D →L[ℝ] ↥G)
    (he : ∀ u (p : P), (T u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix b (e q.1) q.2.val.2) u p)
    {δ : ℝ} (hd : 0 < δ)
    (sol : ∀ f : ↥G, ∃ u : ↥D, ∀ p : P, p.2.val.1 ≤ δ →
      (T u).val.1 (π p) = f.val.1 (π p)) :
    Function.Surjective T :=
  surjective_heat_of_initial_interval hα hc T he hd sol

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∃ (δ : ℝ) (I : Finset X) (ρ : ↥I → X → ℝ) (C r : ↥I → ℝ),
      0 < δ ∧ (∀ x, ∑ i, ρ i x = 1) ∧ (∀ i, 0 ≤ C i) ∧ (∀ i, 0 ≤ r i) ∧
      (∑ i, r i < 1) ∧ ∀ i, ∀ f : ↥G, ∃ u : ↥D, ∃ d : ↥G,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ p : P, p.2.val.1 ≤ δ →
          chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p =
            ρ i (π p).1 * f.val.1 (π p) - d.val.1 (π p)) :
    ∃ F : ↥D ≃L[ℝ] ↥G, ∀ u (p : P), (F u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p :=
  hw.exists_heat_equiv_of_short_cutoffs hS hp hK hc ho hk hα hl hs

-- Solve for each fixed datum without a choice of linear patch solvers.
example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∃ (δ : ℝ) (I : Finset X) (ρ : ↥I → X → ℝ) (C r : ↥I → ℝ),
      0 < δ ∧ (∀ x, ∑ i, ρ i x = 1) ∧ (∀ i, 0 ≤ C i) ∧ (∀ i, 0 ≤ r i) ∧
      (∑ i, r i < 1) ∧ ∀ i, ∀ f : ↥G, ∃ u : ↥D, ∃ d : ↥G,
        ‖u‖ ≤ C i * ‖f‖ ∧ ‖d‖ ≤ r i * ‖f‖ ∧
        ∀ p : P, p.2.val.1 ≤ δ →
          chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p =
            ρ i (π p).1 * f.val.1 (π p) - d.val.1 (π p)) (f : ↥G) :
    ∃ u : ↥D, ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (π p) :=
  (hw.exists_heat_equiv_of_short_cutoffs hS hp hK hc ho hk hα hl hs).elim fun F hF ↦
    ⟨F.symm f, fun p ↦ (hF _ p).symm.trans
      (congrArg (fun b : ↥G ↦ b.val.1 (π p)) (F.apply_symm_apply f))⟩

end KAWA
