module

public import FrameCovariance
import Mathlib.Util.AssertNoSorry

/-!
# Tests of the real-frame contraction formula
-/

public section
namespace KAWA.FrameCovarianceClient

open RealChart Complex Matrix
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Idx" => Fin (Module.finrank ℝ V)

example {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix (Fin n) (Fin n) ℂ)
    (e : Module.Basis ι ℝ V)
    (he : ∀ i j, 2 * (star (e i) ⬝ᵥ (G *ᵥ e j)).re = if i = j then 1 else 0)
    (i j : Fin n) :
    (∑ l, e l i * conj (e l j)) = G⁻¹ i j := by
  refine matrixPair_frame_covariance G e ?_ i j
  intro p q
  rw [matrixPair_apply]
  exact he p q

example (g : ↥(closedForms n X)) (c : Chart n X) {z : V}
    (e : Module.Basis Idx ℝ V)
    (he : ∀ p q, chartMetric g c z (e p) (e q) = if p = q then 1 else 0)
    (i j : Fin n) :
    (∑ l, e l i * conj (e l j)) = (metricMatrix g c z)⁻¹ i j :=
  frame_covariance g c e he i j

/-- A single real frame gives all inverse matrix entries simultaneously
at a point of positivity, without compactness of the chart or manifold. -/
example (g : ↥(closedForms n X)) (c : Chart n X) {z : V} (hz : z ∈ c.val.target)
    (hg : ∀ v : V, v ≠ 0 → 0 < g.val c z ![v,I • v]) :
    ∃ e : Module.Basis Idx ℝ V,
      (∀ p q, chartMetric g c z (e p) (e q) = if p = q then 1 else 0) ∧
      ∀ i j : Fin n, (∑ l, e l i * conj (e l j)) = (metricMatrix g c z)⁻¹ i j := by
  have hp (v : V) (hv : v ≠ 0) : 0 < chartMetric g c z v v := by
    rw [chartMetric_apply g c hz]
    exact hg v hv
  obtain ⟨e,he⟩ := exists_metric_frame (chartMetric_symm g c hz) hp
  exact ⟨e,he,frame_covariance g c e he⟩

end KAWA.FrameCovarianceClient

assert_no_sorry KAWA.RealChart.matrixPair_frame_covariance
#print axioms KAWA.RealChart.matrixPair_frame_covariance
assert_no_sorry KAWA.RealChart.frame_covariance
#print axioms KAWA.RealChart.frame_covariance
