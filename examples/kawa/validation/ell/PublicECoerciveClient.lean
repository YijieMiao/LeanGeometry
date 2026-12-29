module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # The elliptic trace estimate at arbitrary points and at a trace maximum -/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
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

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (F : FunR) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, calabiFunction hp hq x ≤ A * complexLaplacian hq (metricTrace hp q) x + B :=
  path_trace_coercive hp F

example (hp : IsKahler p) (F : FunR) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, IsLocalMax (metricTrace hp q) x → calabiFunction hp hq x ≤ B := by
  obtain ⟨A, B, hA, hB, H⟩ := path_trace_coercive hp F
  refine ⟨B, hB, ?_⟩
  intro s hs k hk u q hq hu he x hx
  have hL := (complexLaplacian_maximum hq (metricTrace hp q) hx).2
  exact (H s hs k hk u q hq hu he x).trans
    (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hA.le hL))

assert_no_sorry KAWA.Elliptic.path_trace_coercive
#print axioms KAWA.Elliptic.path_trace_coercive

end KAWA.Elliptic
