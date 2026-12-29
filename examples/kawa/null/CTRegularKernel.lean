module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Translation of local regularizing kernels in the uniform norm

For use with the positive currents of Collins–Tosatti, arXiv:1304.5216v5, §2.
This file proves the local analytic facts used below, including convergence tested
against every compactly supported smooth function. No global regularization or
control of analytic singularities is asserted.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric TopologicalSpace MeasureTheory
open scoped ContDiff BoundedContinuousFunction Convolution Distributions

namespace KAWA.LocalRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ}

section Translation

variable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)

/-- The translated, reflected test function as an element of the uniform norm space. -/
def kernel (x : E) : E →ᵇ ℝ :=
  TestFunction.toBoundedContinuousFunctionCLM ℝ
    (⟨fun y ↦ f (x - y), hf.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩ :
      𝓓((⊤ : Opens E), ℝ))

@[simp] theorem kernel_apply (x y : E) : kernel hf hc x y = f (x - y) := rfl

include hf in
private theorem derivative_smooth (v : E) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ f z v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

include hc in
private theorem derivative_compact (v : E) :
    HasCompactSupport (fun z ↦ fderiv ℝ f z v) :=
  (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl

variable [FiniteDimensional ℝ E]

private def kernelDerivative (x : E) : E →L[ℝ] E →ᵇ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ kernel (derivative_smooth hf v) (derivative_compact hc v) x
      map_add' := by
        intro u v
        ext y
        exact map_add (fderiv ℝ f (x - y)) u v
      map_smul' := by
        intro a u
        ext y
        exact map_smul (fderiv ℝ f (x - y)) a u }

private theorem hasFDerivAt_kernel (x : E) :
    HasFDerivAt (kernel hf hc) (kernelDerivative hf hc x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hu := (hc.fderiv ℝ).uniformContinuous_of_continuous
    (hf.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [ball_mem_nhds x hδ] with z hz
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro y
  have hz' : z - y ∈ ball (x - y) δ := by
    rwa [Metric.mem_ball, dist_sub_right]
  have hmv := (convex_ball (x - y) δ).norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (φ := fderiv ℝ f (x - y))
    (fun w _ ↦ hf.differentiable (by simp) w)
    (fun w hw ↦ by rw [← dist_eq_norm]; exact (h hw).le) (mem_ball_self hδ) hz'
  rw [sub_sub_sub_cancel_right] at hmv
  exact hmv

theorem fderiv_kernel_apply (x v y : E) :
    fderiv ℝ (kernel hf hc) x v y = fderiv ℝ f (x - y) v := by
  rw [(hasFDerivAt_kernel hf hc x).fderiv]
  rfl

/-- Smoothness in the uniform norm allows arbitrary continuous linear functionals. -/
theorem contDiff_kernel : ContDiff ℝ ∞ (kernel hf hc) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_kernel hf hc x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hasFDerivAt_kernel hf hc x).differentiableAt, by simp, fun v ↦ ?_⟩
    simp_rw [(hasFDerivAt_kernel hf hc _).fderiv]
    exact ih (derivative_smooth hf v) (derivative_compact hc v)

end Translation

end KAWA.LocalRegularization
