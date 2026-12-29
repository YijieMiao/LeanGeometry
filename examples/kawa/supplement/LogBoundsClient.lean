module

import LogBounds
import Mathlib.Util.AssertNoSorry

/-!
# Clients of the metric and logarithmic derivative estimates

The last example takes the smooth positive background path of Theorem 3.6
up to a later time. Its estimate only requires a flow on the shorter
half-open interval and holds for every such flow with one constant.
-/

namespace KAWA.LogBoundsClient

open Set
open scoped Matrix.Norms.Elementwise ContDiff Manifold ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} {T M S : ℝ} {K : Set (Fin n → ℂ)}

assert_no_sorry metric_coordinate_bound_of_comparison
assert_no_sorry initial_metric_coordinate_bound
assert_no_sorry log_coordinate_bound_of_comparison
assert_no_sorry initial_log_coordinate_bound

#print axioms metric_coordinate_bound_of_comparison
#print axioms initial_metric_coordinate_bound
#print axioms log_coordinate_bound_of_comparison
#print axioms initial_log_coordinate_bound

example (h : IsKahler b) (ht : 0 < T) (hm : 0 < M) (e : Chart n X)
    (hc : IsCompact K) (hk : K ⊆ e.val.target) (k : ℕ) :
    ∃ A : ℝ, ∀ f : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b f T →
      (∀ s ∈ Ico 0 T, ∀ (d : Chart n X) p, p ∈ d.val.target → ∀ v : Fin n → ℂ,
        M⁻¹ * b.val d p ![v,Complex.I • v] ≤ (f s).val d p ![v,Complex.I • v] ∧
        (f s).val d p ![v,Complex.I • v] ≤ M * b.val d p ![v,Complex.I • v]) →
      ∀ s ∈ Ico 0 T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (metricMatrix (f s) e) x‖ ≤ A :=
  metric_coordinate_bound_of_comparison h ht hm e hc hk k

example (h : IsKahler b) (h₀ : 0 < flowTime b)
    (h₁ : flowTime b < classTime n X b (firstChernClass b h)) (e : Chart n X)
    (hc : IsCompact K) (hk : K ⊆ e.val.target) (k : ℕ) :
    ∃ A : ℝ, ∀ f : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b f (flowTime b).toReal →
      ∀ s ∈ Ico 0 (flowTime b).toReal, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (metricMatrix (f s) e) x‖ ≤ A :=
  initial_metric_coordinate_bound h h₀ h₁ e hc hk k

example (h : IsKahler b) (ht : 0 < T) (hm : 0 < M) (μ : PositiveVolume n X)
    (e : Chart n X) (hc : IsCompact K) (hk : K ⊆ e.val.target) (k : ℕ) :
    ∃ A : ℝ, ∀ f : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b f T →
      (∀ s ∈ Ico 0 T, ∀ (d : Chart n X) p, p ∈ d.val.target → ∀ v : Fin n → ℂ,
        M⁻¹ * b.val d p ![v,Complex.I • v] ≤ (f s).val d p ![v,Complex.I • v] ∧
        (f s).val d p ![v,Complex.I • v] ≤ M * b.val d p ![v,Complex.I • v]) →
      ∀ s ∈ Ico 0 T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => kahlerLog (f s) μ (e.val.symm y)) x‖ ≤ A :=
  log_coordinate_bound_of_comparison h ht hm μ e hc hk k

example (h : IsKahler b) (h₀ : 0 < flowTime b)
    (h₁ : flowTime b < classTime n X b (firstChernClass b h)) (μ : PositiveVolume n X)
    (e : Chart n X) (hc : IsCompact K) (hk : K ⊆ e.val.target) (k : ℕ) :
    ∃ A : ℝ, ∀ f : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b f (flowTime b).toReal →
      ∀ s ∈ Ico 0 (flowTime b).toReal, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => kahlerLog (f s) μ (e.val.symm y)) x‖ ≤ A :=
  initial_log_coordinate_bound h h₀ h₁ μ e hc hk k

example (h : IsKahler b) (ht : 0 < T) (hs : T < S) (χ : ↥(closedForms n X))
    (hB : ∀ s ∈ Icc 0 S, IsKahler (b + s • χ)) (μ : PositiveVolume n X)
    (hχ : ricciVolume μ = -χ) (e : Chart n X) (hc : IsCompact K)
    (hk : K ⊆ e.val.target) (k : ℕ) :
    ∃ A : ℝ, ∀ f : ℝ → ↥(closedForms n X), IsKahlerRicciFlow b f T →
      ∀ s ∈ Ico 0 T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => kahlerLog (f s) μ (e.val.symm y)) x‖ ≤ A := by
  obtain ⟨_,M,_,hm,hcmp⟩ := flow_trace_and_metric_bounds ht hs hB μ hχ h
  obtain ⟨A,hA⟩ := log_coordinate_bound_of_comparison h ht hm μ e hc hk k
  exact ⟨A,fun f hf ↦ hA f hf (fun s hst ↦ (hcmp f hf s hst).2)⟩

end KAWA.LogBoundsClient
