module

import GlobalHeat
import LeanGeometry.KahlerRicciFlow.HeatApproximation
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA
open Set Filter LeanGeometry
open scoped NNReal Topology Manifold ContDiff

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

assert_no_sorry KAWA.SmoothMetricFamily.exists_global_heat_bounds
#print axioms KAWA.SmoothMetricFamily.exists_global_heat_bounds

example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p = f.val.1 (π p)) → ‖u‖ ≤ C * ‖f‖) ∧
      (∀ u v : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p - chartHeat A v p = f.val.1 (π p)) →
        ‖u - v‖ ≤ C * ‖f‖) ∧
      (∀ f : ↥G, ∃! u : ↥D, ∀ p, chartHeat A u p = f.val.1 (π p)) ∧
      (∀ H : X × ℝ → ℝ, ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H →
        ∃ u : ↥D, ∀ p, chartHeat A u p = H ((π p).1,p.2.val.1)) :=
  hw.exists_global_heat_bounds hS hp hU hK hc ha hl

-- Execute the three original calls with the two exponents, without
-- assuming even a local right inverse for a frozen equation.
example (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hU : ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
      IsCompact (closure (U i)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ha : 0 < α) (hl : α < 1)
    (r : ↥G) :
    ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = r.val.1 (π p) :=
  (hw.exists_global_heat_bounds hS hp hU hK hc ha hl).elim fun _ hh ↦
    (hw.exists_global_heat_bounds hS hp hU hK hc (half_pos ha)
      ((half_lt_self ha).trans hl)).elim fun _ hd ↦
      exists_chartHeat_of_smooth hK hl.le hc ha (fun i ↦ (hU i).1)
        (fun i ↦ (hU i).2.1) _ hd.2.2.1 hh.2.1 hh.2.2.2.2 r

end KAWA
