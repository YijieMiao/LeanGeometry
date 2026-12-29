module

public import ChartTrace
public import InteriorHeat

/-!
# Full real Hessian estimates in the KAWA potential domain

Choose any real linear coordinates and any two nested balls inside a
measuring chart. The graph norm controls the full real jets on the inner
ball, including time zero, even though only the Levi entries are measured
in Hölder norm in the domain.
-/

public section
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

/-- The estimate is uniform over the entire graph domain, before choosing
a trial variation or a solution branch. -/
theorem exists_chart_real_jets (L : EU ≃L[ℝ] V) (ha : 0 < α) (hl : α < 1)
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (i : ↥s) (x : EU)
    {r R : ℝ≥0} (hr : r < R) (hm : MapsTo L (Metric.closedBall x (R : ℝ)) (K i)) :
    ∃ M : ℝ≥0, ∀ u : ↥D,
      let v := fun t z ↦ potentialValue u ((e i).val.symm (L z),t)
      Controlled α (M * ‖u‖₊) (cylinder x r 1) (lower v) ∧
      Controlled α (M * ‖u‖₊) (cylinder x r 1)
        (fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space) := by
  classical
  refine (exists_chart_trace (e := e) (α := α) L ho hk i x R hm).elim fun B hB => ?_
  have hA := complexHeatMatrix_posDef L Matrix.PosDef.one
  refine (interior_heat_jets _ hA x ha hl (T := 1) zero_lt_one hr).elim fun M hM => ?_
  refine ⟨M*B,?_⟩
  intro u v
  refine (hB u).2.elim fun f hf => ?_
  have hh := hM (B * ‖u‖₊) v f (hB u).1 hf.1 hf.2
  rw [← mul_assoc M B] at hh
  exact hh

end KAWA
