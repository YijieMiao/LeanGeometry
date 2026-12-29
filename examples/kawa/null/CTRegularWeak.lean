module

public import CTRegularKernel

/-!
# Weak convergence of the local convolution

The uniform estimate for averaged tests is independent of the evaluation point.
This yields convergence for every linear functional bounded in the uniform norm.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory
open scoped ContDiff BoundedContinuousFunction Convolution Distributions

namespace KAWA.LocalRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Ω : Opens E}

/-- The normalized mollifier at a point of the chart. -/
def bumpKernel (b : ContDiffBump (0 : E)) : E → E →ᵇ ℝ :=
  kernel (f := b.normed μ) b.contDiff_normed b.hasCompactSupport_normed

theorem contDiff_bumpKernel (b : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (bumpKernel μ b) :=
  contDiff_kernel _ _

@[simp] theorem bumpKernel_apply (b : ContDiffBump (0 : E)) (x y : E) :
    bumpKernel μ b x y = b.normed μ (x - y) := rfl

theorem fderiv_bumpKernel_apply (b : ContDiffBump (0 : E)) (x v y : E) :
    fderiv ℝ (bumpKernel μ b) x v y = fderiv ℝ (b.normed μ) (x - y) v :=
  fderiv_kernel_apply _ _ x v y

private theorem integrable_test_smul_bumpKernel (φ : 𝓓(Ω, ℝ)) (b : ContDiffBump (0 : E)) :
    Integrable (fun x ↦ φ x • bumpKernel μ b x) μ :=
  (φ.continuous.smul (contDiff_bumpKernel μ b).continuous).integrable_of_hasCompactSupport
    φ.hasCompactSupport.smul_right

theorem integral_test_smul_bumpKernel_apply (φ : 𝓓(Ω, ℝ)) (b : ContDiffBump (0 : E)) (y : E) :
    (∫ x, φ x • bumpKernel μ b x ∂μ) y =
      (b.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) y := by
  change BoundedContinuousFunction.evalCLM ℝ y (∫ x, φ x • bumpKernel μ b x ∂μ) = _
  rw [← (BoundedContinuousFunction.evalCLM ℝ y).integral_comp_comm
    (integrable_test_smul_bumpKernel μ φ b), convolution_def]
  change (∫ x, φ x * b.normed μ (x - y) ∂μ) = ∫ t, b.normed μ t * φ (y - t) ∂μ
  rw [← integral_sub_left_eq_self (fun x ↦ φ x * b.normed μ (x - y)) μ y]
  simp_rw [sub_sub_cancel_left, b.normed_neg, mul_comm (φ _)]

variable {ι : Type*} {l : Filter ι} {b : ι → ContDiffBump (0 : E)}

/-- The adjoint smoothing operator converges uniformly on each test function. -/
theorem tendsto_averaged_test (φ : 𝓓(Ω, ℝ))
    (hb : Tendsto (fun i ↦ (b i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, φ x • bumpKernel μ (b i) x ∂μ) l
      (𝓝 (TestFunction.toBoundedContinuousFunctionCLM ℝ φ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous) (ε / 2)
      (half_pos hε)
  filter_upwards [hb.eventually (gt_mem_nhds hδ)] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro y
  change ‖(∫ x, φ x • bumpKernel μ (b i) x ∂μ) y - φ y‖ ≤ _
  rw [integral_test_smul_bumpKernel_apply, ← dist_eq_norm]
  exact ContDiffBump.dist_normed_convolution_le φ.continuous.aestronglyMeasurable
    (fun x hx ↦ (h (lt_trans hx hi)).le)

/-- Weak convergence against all smooth test functions with compact support. -/
theorem tendsto_dual_convolution (L : (E →ᵇ ℝ) →L[ℝ] ℝ) (φ : 𝓓(Ω, ℝ))
    (hb : Tendsto (fun i ↦ (b i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, φ x * L (bumpKernel μ (b i) x) ∂μ) l
      (𝓝 (L (TestFunction.toBoundedContinuousFunctionCLM ℝ φ))) := by
  refine (L.continuous.continuousAt.tendsto.comp (tendsto_averaged_test μ φ hb)).congr'
    (Eventually.of_forall fun i ↦ ?_)
  change L (∫ x, φ x • bumpKernel μ (b i) x ∂μ) = _
  rw [← L.integral_comp_comm (integrable_test_smul_bumpKernel μ φ (b i))]
  simp only [map_smul, smul_eq_mul]

end KAWA.LocalRegularization
