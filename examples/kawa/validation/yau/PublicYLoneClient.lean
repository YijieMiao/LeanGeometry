module

import KAWAYau

import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

example [NeZero n] (hp : IsKahler p) (u : FunR) {D : ℝ}
    (hu : ∀ y, -D ≤ metricTrace hp (ddC n X u) y) {s : ℝ} (hs : 0 < s) (x : X) :
    u x - 2 * D * s ≤ ∫ y, heatKernel (realMetric hp) s x y * u y ∂μ(hp) :=
  smoothed_lower hp u hu hs x

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (A : ℝ) :
    ∃ C : ℝ, ∀ u : FunR, (∀ y, -A ≤ metricTrace hp (ddC n X u) y) →
      (∀ x, u x ≤ 0) → (∃ x, u x = 0) → (∫ x, |u x| ∂μ(hp)) ≤ C :=
  potential_l1_of_trace_lower hp A

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) :
    ∃ C : ℝ, ∀ u : FunR, IsKahler (p + ddC n X u) →
      (∀ x, u x ≤ 0) → (∃ x, u x = 0) → (∫ x, |u x| ∂μ(hp)) ≤ C :=
  potential_l1 hp

-- A bound on the deviation from the maximum without a normalization hypothesis.
example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (A : ℝ) :
    ∃ C : ℝ, ∀ u : FunR, (∀ y, -A ≤ metricTrace hp (ddC n X u) y) →
      ∀ z, (∀ y, u y ≤ u z) → (∫ y, |u y - u z| ∂μ(hp)) ≤ C := by
  obtain ⟨C, hC⟩ := potential_l1_of_trace_lower hp A
  refine ⟨C, fun u hu z hz ↦ ?_⟩
  refine hC (u - ContMDiffMap.const (u z)) ?_ ?_ ?_
  · intro y
    rw [← complexLaplacian_eq_trace, map_sub, complexLaplacian_const, sub_zero,
      complexLaplacian_eq_trace]
    exact hu y
  · exact fun y ↦ sub_nonpos.mpr (hz y)
  · exact ⟨z, sub_self (u z)⟩

assert_no_sorry KAWA.Yau.smoothed_lower
#print axioms KAWA.Yau.smoothed_lower
assert_no_sorry KAWA.Yau.potential_l1_of_trace_lower
#print axioms KAWA.Yau.potential_l1_of_trace_lower
assert_no_sorry KAWA.Yau.potential_l1
#print axioms KAWA.Yau.potential_l1

end KAWA.Yau
