module

public import YTest

/-! # Smooth Poisson approximations with the same mean and a pointwise trace inequality -/

public section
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

/-- Transferring a smooth positive density approximation to the potential.
The estimate concerns the trace. Distributional convergence works for all
smooth tests with the same approximants. -/
theorem approximate_from_densities [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp))
    {u : X → ℝ} (hi : Integrable u μ(hp))
    (h : ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * u x ∂μ(hp)) =
      (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp))
    (ρ : ℝ → FunR)
    (hr : ∀ t > 0, (∀ x, 0 ≤ ρ t x) ∧ (∫ x, ρ t x ∂μ(hp)) = ν.real univ)
    (hw : ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * ρ t x ∂μ(hp)) (𝓝[>] 0)
      (𝓝 (∫ x, g x ∂ν))) :
    ∃ v : ℝ → FunR, (∀ t > 0, (∫ x, v t x ∂μ(hp)) = ∫ x, u x ∂μ(hp)) ∧
      (∀ t > 0, ∀ x, 0 ≤ a x + metricTrace hp (ddC n X (v t)) x) ∧
      ∀ g : FunR, Tendsto (fun t ↦ ∫ x, g x * v t x ∂μ(hp)) (𝓝[>] 0)
        (𝓝 (∫ x, g x * u x ∂μ(hp))) := by
  have hs (k : FunR) := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    k.contMDiff.continuous
  have he (t : ℝ) : ∃ w : FunR, 0 < t →
      (∫ x, w x ∂μ(hp)) = (∫ x, u x ∂μ(hp)) ∧
      ∀ x, metricTrace hp (ddC n X w) x = ρ t x - a x := by
    by_cases ht : 0 < t
    · obtain ⟨w,hwm,hwd⟩ := solve_with_mass hp (ρ t - a) (by
        change (∫ x, ρ t x - a x ∂μ(hp)) = 0
        rw [integral_sub (hs _) (hs _), (hr t ht).2, hm, sub_self]) (∫ x, u x ∂μ(hp))
      exact ⟨w,fun _ ↦ ⟨hwm,hwd⟩⟩
    exact ⟨0,fun hpos ↦ (ht hpos).elim⟩
  choose v hv using he
  refine ⟨v,fun t ht ↦ (hv t ht).1,?_,weak_convergence hp hi v ?_ ?_⟩
  · intro t ht x
    rw [(hv t ht).2 x, add_sub_cancel]
    exact (hr t ht).1 x
  · exact (eventually_mem_nhdsWithin).mono fun t ht ↦ (hv t ht).1
  intro g
  rw [h g]
  apply ((hw g).sub_const _).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  simp_rw [(hv t ht).2, mul_sub]
  exact (integral_sub (integrable_smooth_mul hp (hs (ρ t)) g)
    (integrable_smooth_mul hp (hs a) g)).symm

end KAWA.Yau
