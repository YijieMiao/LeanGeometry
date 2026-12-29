module

import KAWAYau

import Mathlib.Util.AssertNoSorry

/-! The normalized linearized solution is common to all reference volumes. -/

open KAWA KAWA.Yau MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p q : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

assert_no_sorry KAWA.Yau.log_derivative
assert_no_sorry KAWA.Yau.normalized_trace_unique
assert_no_sorry KAWA.Yau.normalized_log_derivative_unique

example (hp : IsKahler p) (hq : IsKahler q)
    (g : FunR) (c : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ Real.log (relativeDet hp (q + t • ddC n X g) x) + t * c)
      (metricTrace hq (ddC n X g) x + c) 0 :=
  log_derivative hp hq g c x

variable [ConnectedSpace X] [NeZero n]

example (hq : IsKahler q) (f : FunR) :
    ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧
      ∀ x, metricTrace hq (ddC n X z.1) x + z.2 = f x :=
  normalized_trace_unique hq f

example (hp : IsKahler p) (hq : IsKahler q) (f : FunR) :
    ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧
      ∀ x, HasDerivAt (fun t : ℝ ↦
        Real.log (relativeDet hp (q + t • ddC n X z.1) x) + t * z.2) (f x) 0 :=
  normalized_log_derivative_unique hp hq f

example (hq : IsKahler q) (f : FunR) :
    ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧
      ∀ (p : ↥(closedForms n X)) (hp : IsKahler p) (x : X),
        HasDerivAt (fun t : ℝ ↦ Real.log (relativeDet hp (q + t • ddC n X z.1) x) + t * z.2)
          (f x) 0 := by
  obtain ⟨z, ⟨hm, he⟩, hu⟩ := normalized_trace_unique hq f
  refine ⟨z, ⟨hm, fun _ hp x ↦ ?_⟩, ?_⟩
  · rw [← he x]
    exact log_derivative hp hq z.1 z.2 x
  rintro w ⟨hw, h⟩
  exact hu w ⟨hw, fun x ↦ (log_derivative hq hq w.1 w.2 x).unique (h q hq x)⟩
