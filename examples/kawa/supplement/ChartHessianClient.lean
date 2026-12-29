module

import ChartHessian
import Mathlib.Util.AssertNoSorry

/-!
# Interior real Hessian estimate at every center of a measuring chart
-/

namespace KAWA
open Set Filter Matrix LeanGeometry KAWA.Cutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped Topology NNReal ENNReal ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type*} [Fintype ι] {α : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
local notation "D" => (potentialDomain s e K U (α : ℝ))
variable [Nonempty ι]

assert_no_sorry bounded_continuation
#print axioms bounded_continuation
assert_no_sorry lower_of_bounded
#print axioms lower_of_bounded
assert_no_sorry exists_bounded_truncation
#print axioms exists_bounded_truncation
assert_no_sorry interior_heat_jets
#print axioms interior_heat_jets
assert_no_sorry exists_chart_real_jets
#print axioms exists_chart_real_jets

example (L : EU ≃L[ℝ] V) (ha : 0 < α) (hl : α < 1)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (i : ↥s) (x : EU)
    {r R : ℝ≥0} (hr : r < R) (hm : MapsTo L (Metric.closedBall x (R : ℝ)) (K i)) :
    ∃ M : ℝ≥0, ∀ u : ↥D,
      let v := fun t z ↦ potentialValue u ((e i).val.symm (L z),t)
      Controlled α (M * ‖u‖₊) (cylinder x r 1) (lower v) ∧
      Controlled α (M * ‖u‖₊) (cylinder x r 1)
        (fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space) :=
  exists_chart_real_jets (e := e) L ha hl ho hk i x hr hm

example (L : EU ≃L[ℝ] V) (ha : 0 < α) (hl : α < 1)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (i : ↥s)
    (x : V) (hx : x ∈ interior (K i)) :
    let x₀ := L.symm x
    ∃ r : ℝ≥0, 0 < r ∧ ∃ M : ℝ≥0, ∀ u : ↥D,
      let v := fun t z ↦ potentialValue u ((e i).val.symm (L z),t)
      Controlled α (M * ‖u‖₊) (cylinder x₀ r 1) (lower v) ∧
      Controlled α (M * ‖u‖₊) (cylinder x₀ r 1)
        (fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space) := by
  intro x₀
  have h : (K i) ∈ 𝓝 (L x₀) := by
    rw [show L x₀ = x from L.apply_symm_apply _]
    exact mem_interior_iff_mem_nhds.mp hx
  have hu : L ⁻¹' K i ∈ 𝓝 x₀ := L.continuous.continuousAt.preimage_mem_nhds h
  refine (Metric.nhds_basis_closedBall.mem_iff.mp hu).elim fun r hrh ↦ ?_
  have hr := hrh.1
  have hsub := hrh.2
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hm : MapsTo L (Metric.closedBall x₀ (R : ℝ)) (K i) := fun _ hz ↦ hsub hz
  obtain ⟨r,hr',hrR⟩ := exists_between (show 0 < R from NNReal.coe_pos.mp hr)
  exact ⟨r,hr',exists_chart_real_jets (e := e) L ha hl ho hk i x₀ hrR hm⟩

end KAWA
