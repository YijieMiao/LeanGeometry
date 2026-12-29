module

import ChartSource
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set LeanGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
variable (L : EuclideanSpace ℝ ι ≃L[ℝ] (Fin n → ℂ))
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {s : Finset X}
    {K : X → Set (Fin n → ℂ)} {e : X → Chart n X} {α : ℝ≥0}
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ≥0}
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) ((r : ℝ)^2))
    (Metric.closedBall x₀ (r : ℝ))
assert_no_sorry KAWA.restrict_chartForcing
assert_no_sorry KAWA.exists_local_heat_of_chartForcing

example (i : ↥s) (hr : (r : ℝ)^2 ≤ 1)
    (hk : L '' Metric.closedBall x₀ (r : ℝ) ⊆ K i)
    (f : ↥(chartForcing s e K (α : ℝ))) :
    let g := fun p : ParabolicPoint EU ↦ f.val.1
      ((e i).val.symm (L p.space),projIcc 0 1 zero_le_one p.time)
    let C : ℝ≥0 := ‖f‖₊ * (1 + (‖L.toContinuousLinearMap‖₊ ^ 2 + 1) ^ ((α : ℝ)/2))
    (∀ p ∈ Q, ‖g p‖ ≤ C) ∧ HolderWith C α ((Q).domRestrict g) :=
  restrict_chartForcing L i hr hk f

open scoped Manifold Topology ContDiff
variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}

example [DecidableEq ι] [Nonempty ι]
    (i : ↥s) (hx : L x₀ ∈ interior (K i)) (hk : K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) :
    ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ)^2 ≤ 1 ∧
      L '' Metric.closedBall x₀ (r : ℝ) ⊆ K i ∧ ∃ M : ℝ≥0,
      ∀ f : ↥(chartForcing s e K (α : ℝ)), ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((r : ℝ)^2))
          (L '' Metric.closedBall x₀ (r : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((r : ℝ)^2), ∀ z ∈ L '' Metric.closedBall x₀ (r : ℝ),
          HasDerivAt (fun a ↦ u a z)
            (((metricMatrix (w t) (e i) z)⁻¹ *
              leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re +
              f.val.1 ((e i).val.symm z,projIcc 0 1 zero_le_one t)) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((r : ℝ)^2))
          (Metric.closedBall x₀ (r : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * ‖f‖₊) :=
  exists_local_heat_of_chartForcing L i hx hk hw hS hp ha hl

-- Use only the same chart cover as the global trial. The chart and radius
-- are chosen at the point x before receiving any datum.
example [DecidableEq ι] [Nonempty ι]
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hK : ∀ i, K i ⊆ (e i).val.target)
    (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (ha : 0 < α) (hl : α < 1) (x : X) :
    ∃ i : ↥s, x ∈ (e i).val.source ∧
    ∃ x₀ : EU, L x₀ = (e i).val x ∧
    ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ)^2 ≤ 1 ∧
      L '' Metric.closedBall x₀ (r : ℝ) ⊆ K i ∧ ∃ M : ℝ≥0,
      ∀ f : ↥(chartForcing s e K (α : ℝ)), ∃ u : ℝ → V → ℝ, u 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((r : ℝ)^2))
          (L '' Metric.closedBall x₀ (r : ℝ))) u ∧
        (∀ t ∈ Icc 0 ((r : ℝ)^2), ∀ z ∈ L '' Metric.closedBall x₀ (r : ℝ),
          HasDerivAt (fun a ↦ u a z)
            (((metricMatrix (w t) (e i) z)⁻¹ *
              leviMatrix (fderiv ℝ (fderiv ℝ (u t)) z)).trace.re +
              f.val.1 ((e i).val.symm z,projIcc 0 1 zero_le_one t)) t) ∧
        eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 ((r : ℝ)^2))
          (Metric.closedBall x₀ (r : ℝ))) (fun t ↦ u t ∘ L) ≤ ↑(M * ‖f‖₊) := by
  obtain ⟨i,hi,hx,hi'⟩ := hc x
  refine ⟨⟨i,hi⟩,hx,L.symm ((e i).val x),L.apply_symm_apply _,?_⟩
  apply exists_local_heat_of_chartForcing L _ _ (hK i) hw hS hp ha hl
  rw [L.apply_symm_apply]
  exact hi'

end KAWA
