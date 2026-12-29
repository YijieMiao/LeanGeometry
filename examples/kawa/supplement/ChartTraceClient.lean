module

import ChartTrace
import Mathlib.Util.AssertNoSorry

/-!
# Checking the graph estimate at an arbitrary interior point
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

assert_no_sorry exists_chart_trace
#print axioms exists_chart_trace

example (L : EU ≃L[ℝ] V) (ho : ∀ i, IsOpen (U i))
    (hk : ∀ i, K i ⊆ U i) (i : ↥s) (x₀ : EU) (R : ℝ≥0)
    (hm : MapsTo L (Metric.closedBall x₀ (R : ℝ)) (K i)) :
    ∃ M : ℝ≥0, ∀ u : ↥D,
      let v := fun t z ↦ potentialValue u ((e i).val.symm (L z),t)
      v 0 = 0 ∧ ∃ f : ℝ → EU → ℝ, Controlled α (M * ‖u‖₊)
        (cylinder x₀ R 1) (fun p ↦ f p.time p.space) ∧
        ∀ p ∈ cylinder x₀ R 1,
          let b := matrixLap (complexHeatMatrix L 1)
            (fderiv ℝ (fderiv ℝ (v p.time)) p.space) + f p.time p.space
          ContDiffAt ℝ 2 (v p.time) p.space ∧
          HasDerivWithinAt (fun r ↦ v r p.space) b J p.time ∧
          ‖v p.time p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖fderiv ℝ (v p.time) p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖fderiv ℝ (fderiv ℝ (v p.time)) p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖b‖ ≤ ↑(M * ‖u‖₊) :=
  exists_chart_trace (e := e) (α := α) L ho hk i x₀ R hm

/-- At every interior point the radius, positive symbol and source
constant can all be chosen before seeing the potential. -/
example [DecidableEq ι] (L : EU ≃L[ℝ] V)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (i : ↥s)
    (x : V) (hx : x ∈ interior (K i)) :
    let x₀ := L.symm x
    (complexHeatMatrix L 1).PosDef ∧ ∃ R : ℝ≥0, 0 < R ∧
      MapsTo L (Metric.closedBall x₀ (R : ℝ)) (K i) ∧
    ∃ M : ℝ≥0, ∀ u : ↥D,
      let v := fun t z ↦ potentialValue u ((e i).val.symm (L z),t)
      v 0 = 0 ∧ ∃ f : ℝ → EU → ℝ, Controlled α (M * ‖u‖₊)
        (cylinder x₀ R 1) (fun p ↦ f p.time p.space) ∧
        ∀ p ∈ cylinder x₀ R 1,
          let b := matrixLap (complexHeatMatrix L 1)
            (fderiv ℝ (fderiv ℝ (v p.time)) p.space) + f p.time p.space
          ContDiffAt ℝ 2 (v p.time) p.space ∧
          HasDerivWithinAt (fun r ↦ v r p.space) b J p.time ∧
          ‖v p.time p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖fderiv ℝ (v p.time) p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖fderiv ℝ (fderiv ℝ (v p.time)) p.space‖ ≤ ↑(M * ‖u‖₊) ∧
          ‖b‖ ≤ ↑(M * ‖u‖₊) := by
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
  exact ⟨complexHeatMatrix_posDef L Matrix.PosDef.one, R, NNReal.coe_pos.mp hr, hm,
    exists_chart_trace (e := e) (α := α) L ho hk i x₀ R hm⟩

end KAWA
