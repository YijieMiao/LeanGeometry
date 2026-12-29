module

public import MClosed
public import MStrict

/-! # Simultaneous local currents and a global trace measure -/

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

theorem trace_measure (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L) :
    ∃ μ : @Measure X (borel X), IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) α ∧
      ∀ g : FunR, action hp α u (weight (metricTrace hp) g) = ∫ x, g x ∂μ := by
  obtain ⟨μ, hμ, he, hw⟩ := weight_measure (action hp α u) hT (trace_test hp)
  exact ⟨μ, hμ, he.trans (action_trace hp α u), hw⟩

/-- Nefness alone suffices for the non-strict construction. A single
correction works for all charts, all coefficients and all scalar weights. -/
theorem nef_currents (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    ∃ (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L),
      (∀ a : X, (chartCurrent hp (achart V a) (action hp α u) hT).IsClosed) ∧
      ∃ μ : @Measure X (borel X), IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) α ∧
        ∀ g : FunR, action hp α u (weight (metricTrace hp) g) = ∫ x, g x ∂μ := by
  obtain ⟨u, hT⟩ := nef_pairing hp ha
  exact ⟨u, hT, chartCurrent_closed hp α u hT, trace_measure hp α u hT⟩

/-- Conditional strict statement. The smooth prescribed volume problem
is displayed in full and is not asserted here. -/
theorem strict_currents [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    ∃ t : ℝ, 0 < t ∧
      ∃ (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L),
        (∀ L ∈ tests n X, t * pair hp L p ≤ action hp α u L) ∧
        (∀ a : X, (chartCurrent hp (achart V a) (action hp α u) hT).IsClosed) ∧
        (∀ (a : X) (φ : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ φ z) → ∀ v : V,
          t * (∫ z, φ z * p.val (achart V a) z ![v, Complex.I • v] ∂coordHaar n) ≤
            (chartCurrent hp (achart V a) (action hp α u) hT).act φ ![v, Complex.I • v]) ∧
        ∃ μ : @Measure X (borel X), IsFiniteMeasure μ ∧ μ.real univ = pair hp (metricTrace hp) α ∧
          ∀ g : FunR, action hp α u (weight (metricTrace hp) g) = ∫ x, g x ∂μ := by
  obtain ⟨t, ht, u, hu⟩ := strict_pairing hp ha hv hy
  have hT : ∀ L ∈ tests n X, 0 ≤ action hp α u L :=
    fun L hL ↦ le_trans (mul_nonneg ht.le (integral_nonneg (test_nonneg hL hp))) (hu L hL)
  exact ⟨t, ht, u, hT, hu, chartCurrent_closed hp α u hT,
    chartCurrent_lower hp _ hT t hu, trace_measure hp α u hT⟩

end KAWA.Mass
