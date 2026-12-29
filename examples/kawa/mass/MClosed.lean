module

public import MCycle
public import MCurrent

/-! # Chart currents of a common action are distributionally closed -/

public section
noncomputable section
namespace KAWA.Mass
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

open scoped Distributions

/-- The current in the ordinary affine coordinates of a holomorphic chart.
A single scalar action supplies all coefficients in all charts. -/
@[expose] def chartCurrent (hp : IsKahler p) (e : Chart n X)
    (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L) :
    LocalRegularization.PositiveCurrent (domain e) (imag n) :=
  current e (normalize hp e) (normalize_pos hp e) T hT

theorem chartCurrent_apply (hp : IsKahler p) (e : Chart n X)
    (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L)
    (φ : 𝓓(domain e, ℝ)) (v : Fin 2 → V) :
    (chartCurrent hp e T hT).act φ v = T (probePair e (v 0) (v 1) (normalize hp e φ)) :=
  current_apply e _ _ T hT φ v

theorem chartCurrent_closed (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) (a : X) :
    (chartCurrent hp (achart V a) (action hp α u) hT).IsClosed := by
  intro φ v
  have h := action_boundary hp α u a φ v
  simp only [boundary, map_sum, map_smul] at h
  simpa only [chartCurrent_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    smul_eq_mul] using h

/-- The global lower bound specializes to a lower bound by the actual metric
form on each preferred chart, tested against every nonnegative test. -/
theorem chartCurrent_lower (hp : IsKahler p) (T : Test n X →ₗ[ℝ] ℝ)
    (hT : ∀ L ∈ tests n X, 0 ≤ T L) (t : ℝ)
    (ht : ∀ L ∈ tests n X, t * pair hp L p ≤ T L) (a : X)
    (φ : 𝓓(domain (achart V a), ℝ)) (hφ : ∀ z, 0 ≤ φ z) (v : V) :
    t * (∫ z, φ z * p.val (achart V a) z ![v, Complex.I • v] ∂coordHaar n) ≤
      (chartCurrent hp (achart V a) T hT).act φ ![v, Complex.I • v] := by
  rw [chartCurrent_apply, ← pair_probePair hp a]
  apply ht
  rw [probe_diagonal]
  exact probe_pos _ _ _ (normalize_pos hp _ φ hφ)

end KAWA.Mass
