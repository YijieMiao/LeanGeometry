module

public import Autonomous
public import ZeroHeat

/-!
# Global zero-initial heat equation on a compact Kähler manifold

The estimate controls the actual graph norm including time derivatives,
spatial jets and all real and imaginary parts of the complex Hessian.
The forcing can take nonzero values on the initial time slice.
-/

public section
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

/-- The two graph estimates, unique solvability and the smooth datum
application, with constants chosen before all forcing and solutions. -/
theorem SmoothMetricFamily.exists_global_heat_bounds (hw : SmoothMetricFamily w S)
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
        ∃ u : ↥D, ∀ p, chartHeat A u p = H ((π p).1,p.2.val.1)) := by
  apply hw.exists_heat_bounds hS hp hK hc (fun i ↦ (hU i).1) (fun i ↦ (hU i).2.1) ha hl
  intro a f
  by_cases hn : n = 0
  · subst n
    exact ((exists_heat_bounds_zero_dim U hc ha
      (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2)).2.2 f).exists
  exact exists_fixed_heat hn (hp a.val a.property) hU hK hc ha hl f

end KAWA
