module

public import MCycle
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Second derivatives of compactly supported tests on an open set -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : TopologicalSpace.Opens E}

omit [FiniteDimensional ℝ E] in
theorem integrable_test_mul (φ : 𝓓(Ω, ℝ)) (g : E → ℝ)
    (hg : ∀ z ∈ Ω, ContinuousAt g z) : Integrable (fun z ↦ φ z * g z) μ := by
  have hc : Continuous (fun z ↦ φ z * g z) :=
    (φ.contDiff.continuous.continuousOn.mul (show ContinuousOn g Ω from
      fun z hz ↦ (hg z hz).continuousWithinAt)).continuous_of_tsupport_subset Ω.isOpen
        (tsupport_mul_subset_left.trans φ.tsupport_subset)
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

private theorem parts (φ : 𝓓(Ω, ℝ)) (g : E → ℝ) (hg : ∀ z ∈ Ω, ContDiffAt ℝ ∞ g z)
    (v : E) :
    (∫ z, φ z * fderiv ℝ g z v ∂μ) =
      -∫ z, (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) z * g z ∂μ := by
  have htest := integrable_test_mul μ (TestFunction.lineDerivCLM ℝ v φ) g
    (fun z hz ↦ (hg z hz).continuousAt)
  simp_rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top] at htest ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable htest
    (integrable_test_mul μ φ _ fun z hz ↦
      ((hg z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    (integrable_test_mul μ φ g fun z hz ↦ (hg z hz).continuousAt)
    (fun z _ ↦ φ.contDiff.differentiable (by simp) z)
    (fun z hz ↦ (hg z (φ.tsupport_subset hz)).differentiableAt (by simp))

/-- Directional derivatives on the scalar test, in the adjoint order. -/
@[expose] def twice (φ : 𝓓(Ω, ℝ)) (v w : E) : 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ w (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ))

theorem integrate_twice (φ : 𝓓(Ω, ℝ)) (g : E → ℝ) (hg : ∀ z ∈ Ω, ContDiffAt ℝ ∞ g z)
    (v w : E) :
    (∫ z, φ z * fderiv ℝ (fderiv ℝ g) z v w ∂μ) = ∫ z, twice φ v w z * g z ∂μ := by
  have hd (z : E) (hz : z ∈ Ω) := (hg z hz).fderiv_right (m := ∞) (by simp)
  have h := parts μ φ (fun z ↦ fderiv ℝ g z w)
    (fun z hz ↦ (hd z hz).clm_apply contDiffAt_const) v
  rw [parts μ _ g hg w, neg_neg] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) h
  by_cases hz : z ∈ Ω
  · have he := ((hd z hz).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const w z (𝕜 := ℝ))
    rw [he.fderiv]
    simp
  · simp only [image_eq_zero_of_notMem_tsupport (fun hu ↦ hz (φ.tsupport_subset hu)), zero_mul]

end KAWA.Mass
