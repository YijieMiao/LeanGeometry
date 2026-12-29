module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Pointwise checks for the normalized inverse in the uniform norm -/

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

example (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : FunR, (∫ x, u x ∂μ(hp)) = 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ x, |metricTrace hp (ddC n X u) x| ≤ A) → ∀ x, |u x| ≤ C * A :=
  trace_inverse_bound hp

example (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f u : FunR) (c : ℝ), (∫ x, u x ∂μ(hp)) = 0 →
      (∀ x, metricTrace hp (ddC n X u) x + c = f x) → ∀ A : ℝ, 0 ≤ A →
      (∀ x, |f x| ≤ A) → |c| ≤ A ∧ ∀ x, |u x| ≤ C * A :=
  normalized_trace_bound hp

example (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : FunR, ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hp)) = 0 ∧
      (∀ x, metricTrace hp (ddC n X z.1) x + z.2 = f x) ∧
      ∀ A : ℝ, 0 ≤ A → (∀ x, |f x| ≤ A) → |z.2| ≤ A ∧ ∀ x, |z.1 x| ≤ C * A :=
  normalized_trace_unique_bound hp

-- Compare any two normalized solutions, using a single constant for both data.
example (hp : IsKahler p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g u v : FunR) (b c A : ℝ),
      (∫ x, u x ∂μ(hp)) = 0 → (∫ x, v x ∂μ(hp)) = 0 →
      (∀ x, metricTrace hp (ddC n X u) x + b = f x) →
      (∀ x, metricTrace hp (ddC n X v) x + c = g x) →
      0 ≤ A → (∀ x, |f x - g x| ≤ A) →
      |b - c| ≤ A ∧ ∀ x, |u x - v x| ≤ C * A := by
  obtain ⟨C, hC, H⟩ := normalized_trace_bound hp
  refine ⟨C, hC, ?_⟩
  intro f g u v b c A hu hv hf hg hA hfg
  refine H (f - g) (u - v) (b - c) ?_ ?_ A hA hfg
  · have hi (w : FunR) := integrable_of_continuous_riemannianVolumeMeasure
      (realMetric hp) w.contMDiff.continuous
    change (∫ x, u x - v x ∂μ(hp)) = 0
    rw [integral_sub (hi u) (hi v), hu, hv, sub_zero]
  · intro x
    rw [map_sub, map_sub]
    change metricTrace hp (ddC n X u) x - metricTrace hp (ddC n X v) x +
      (b - c) = f x - g x
    rw [sub_add_sub_comm, hf, hg]

assert_no_sorry KAWA.Elliptic.trace_inverse_bound
assert_no_sorry KAWA.Elliptic.normalized_trace_bound
assert_no_sorry KAWA.Elliptic.normalized_trace_unique_bound
#print axioms KAWA.Elliptic.trace_inverse_bound
#print axioms KAWA.Elliptic.normalized_trace_bound
#print axioms KAWA.Elliptic.normalized_trace_unique_bound

end KAWA.Elliptic
