module

import MScalarRigidity
import Mathlib.Util.AssertNoSorry

/-! # Comparing an arbitrary solution of the trace equation with the algebraic potential -/

namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [NeZero n] {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

example (hp : IsKahler p) (f : FunR) :
    ∃ (g : FunR) (c : ℝ), f = metricTrace hp (ddC n X g) + c • (1 : FunR) :=
  exists_trace_ddC_add_const hp f

example (hp : IsKahler p) (U W : FunR →ₗ[ℝ] ℝ)
    (h : ∀ g : FunR, U (metricTrace hp (ddC n X g)) = W (metricTrace hp (ddC n X g))) :
    ∃ C : ℝ, ∀ f : FunR, U f = W f + C * ∫ x, f x ∂μ(hp) :=
  eq_add_integral_of_trace_ddC_eq hp U W h

example (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.real univ = pair hp (metricTrace hp) α ∧
      ∀ W : FunR →ₗ[ℝ] ℝ,
        (∀ g : FunR, W (metricTrace hp (ddC n X g)) =
          (∫ x, g x ∂ν) - ∫ x, g x * metricTrace hp α x ∂μ(hp)) →
        ∃ C : ℝ, ∀ f : FunR, potential hp u f = W f + C * ∫ x, f x ∂μ(hp) := by
  obtain ⟨ν, hfin, hm, hν⟩ := potential_trace_measure hp α u hT
  refine ⟨ν, hfin, hm, fun W hW => ?_⟩
  exact eq_add_integral_of_trace_ddC_eq hp (potential hp u) W
    (fun g => (hν g).trans (hW g).symm)

assert_no_sorry exists_trace_ddC_add_const
assert_no_sorry eq_add_integral_of_trace_ddC_eq

end KAWA.Mass
