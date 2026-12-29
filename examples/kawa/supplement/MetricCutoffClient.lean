module

import MetricCutoff
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter LeanGeometry Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise Topology Manifold ContDiff
set_option maxHeartbeats 1500000

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)} {s : Finset X}
  {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}
  {x₀ : EuclideanSpace ℝ ι}
local notation "EU" => EuclideanSpace ℝ ι
local notation "J" => (Icc (0 : ℝ) 1)

assert_no_sorry KAWA.exists_chart_cutoff_control

example (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
    (i : ↥s) (hx : L x₀ ∈ interior (K i)) (hk : K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    let A := fun t x ↦ complexHeatMatrix L (metricMatrix (w t) (e i) (L x))
    ∃ b : ℝ≥0, 0 < b ∧ b ≤ 1 ∧ L '' Metric.closedBall x₀ (b : ℝ) ⊆ K i ∧
      ∃ H : ℝ≥0, ∀ r < b, ∀ χ : EU → ℝ, ContDiff ℝ 3 χ →
        ∀ ε : ℝ≥0, 0 < ε → ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ b^2 ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
        let g := fun y : ParabolicPoint EU ↦ f.val.1
          ((e i).val.symm (L y.space),projIcc 0 1 zero_le_one y.time)
        ∃ u : ℝ → EU → ℝ, u 0 = 0 ∧ IsParabolicC2On (cylinder x₀ b t) u ∧
        (∀ p ∈ cylinder x₀ b t, HasDerivAt (fun z ↦ u z p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)
            + g p) p.time) ∧
        eParabolicC2HolderGaugeOn α (cylinder x₀ b t) u ≤ ↑(H * ‖f‖₊) ∧
        Controlled α (ε * ‖f‖₊) (cylinder x₀ r t) (lower u) ∧
        Controlled α (ε * ‖f‖₊) (cylinder x₀ r t) (fun p ↦
          χ p.space * g p - (deriv (fun z ↦ χ p.space * u z p.space) p.time -
          matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space))) :=
  exists_chart_cutoff_control L i hx hk hw hS hp ha hl

-- Specialize to the concentric half ball after choosing the radius.
example (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
    (i : ↥s) (hx : L x₀ ∈ interior (K i)) (hk : K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    let A := fun t x ↦ complexHeatMatrix L (metricMatrix (w t) (e i) (L x))
    ∃ b : ℝ≥0, 0 < b ∧ b ≤ 1 ∧ L '' Metric.closedBall x₀ (b : ℝ) ⊆ K i ∧
      ∃ H : ℝ≥0, ∀ χ : EU → ℝ, ContDiff ℝ 3 χ →
        ∀ ε : ℝ≥0, 0 < ε → ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ b^2 ∧
        ∀ t ≤ τ, ∀ f : ↥(chartForcing s e K (α : ℝ)),
        let g := fun y : ParabolicPoint EU ↦ f.val.1
          ((e i).val.symm (L y.space),projIcc 0 1 zero_le_one y.time)
        ∃ u : ℝ → EU → ℝ, u 0 = 0 ∧ IsParabolicC2On (cylinder x₀ b t) u ∧
        (∀ p ∈ cylinder x₀ b t, HasDerivAt (fun z ↦ u z p.space)
          (matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space)
            + g p) p.time) ∧
        eParabolicC2HolderGaugeOn α (cylinder x₀ b t) u ≤ ↑(H * ‖f‖₊) ∧
        Controlled α (ε * ‖f‖₊) (cylinder x₀ (b/2) t) (lower u) ∧
        Controlled α (ε * ‖f‖₊) (cylinder x₀ (b/2) t) (fun p ↦
          χ p.space * g p - (deriv (fun z ↦ χ p.space * u z p.space) p.time -
          matrixLap (A p.time p.space) (fderiv ℝ (fderiv ℝ (χ * u p.time)) p.space))) := by
  obtain ⟨b,hb,h1,hK,H,hH⟩ := exists_chart_cutoff_control L i hx hk hw hS hp ha hl
  exact ⟨b,hb,h1,hK,H,hH (b/2) (half_lt_self hb)⟩

end KAWA
