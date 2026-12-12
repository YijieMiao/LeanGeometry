module

public import LeanWorkspace.KAWA.LeviTransform
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-!
# The maximum point inequalities of KAWA §2.3, p. 7

We use the complex trace `tr(g⁻¹ H)`, with no factor of two. Complex
inequalities here use the real-axis order, so the trace conclusion
includes reality of the trace. No commutativity of `g` and `H` is needed.
-/

public section

namespace KAWA

open Set Filter Matrix Complex
open scoped Manifold ContDiff Topology ComplexOrder MatrixOrder

/-- Local version of the second derivative test. Clipping above the value
at zero leaves the function unchanged on a neighbourhood of zero. -/
theorem second_deriv_nonpos_at_local_max {f D : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ r in 𝓝 0, HasDerivAt f (D r) r) (h₂ : HasDerivAt D d 0)
    (hm : IsLocalMax f 0) : d ≤ 0 := by
  let g : ℝ → ℝ := fun r ↦ min (f r) (f 0)
  have heq : g =ᶠ[𝓝 0] f := (show ∀ᶠ r in 𝓝 0, f r ≤ f 0 from hm).mono
    fun _ hr ↦ min_eq_left hr
  refine second_deriv_nonpos_at_max (f := g) ?_ h₂ ?_
  · filter_upwards [h, eventually_eventually_nhds.mpr heq] with r hr he
    exact hr.congr_of_eventuallyEq he
  · intro r
    rw [heq.eq_of_nhds]
    exact min_le_right _ _

/-- The trace of a negative semidefinite matrix in a positive metric is
nonpositive, by cyclicity and a Gram factorization of the inverse metric. -/
theorem trace_inv_mul_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H g : Matrix ι ι ℂ} (hH : H ≤ 0) (hg : g.PosDef) :
    (g⁻¹ * H).trace ≤ 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.inv.posSemidef.nonneg
  have hneg := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hH)
  have h := (hneg.mul_mul_conjTranspose_same R).trace_nonneg
  rw [trace_mul_cycle, ← star_eq_conjTranspose, ← hR, Matrix.mul_neg, trace_neg] at h
  exact neg_nonneg.mp h

/-- The second derivative test on each complex line in the chart. -/
theorem chartHessian_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (ι → ℂ) X] {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ 2 (f ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x))
    (hx : IsLocalMax f x) : chartHessian ι f x hf ≤ 0 := by
  let e := chartAt (ι → ℂ) x
  let p : (ι → ℂ) → ℝ → X := fun z r ↦ e.symm (e x + r • z)
  have hp₀ : ∀ z, p z 0 = x := by
    intro z
    simp only [p, zero_smul, add_zero]
    exact e.left_inv (mem_chart_source _ _)
  have hp : ∀ z, ∀ᶠ r in 𝓝 0, f (p z r) ≤ f x := by
    intro z
    have hc : Continuous fun r : ℝ ↦ e x + r • z :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht := (e.continuousAt_symm (e.map_source (mem_chart_source _ x))).tendsto
    rw [e.left_inv (mem_chart_source _ x)] at ht
    exact (ht.comp (hc.tendsto' 0 (e x) (by rw [zero_smul, add_zero]))).eventually
      (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hx)
  apply neg_nonneg.mp
  apply Matrix.nonneg_iff_posSemidef.mpr
  refine PosSemidef.of_dotProduct_mulVec_nonneg (chartHessian_isHermitian hf).neg ?_
  intro z
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, Complex.nonpos_iff]
  constructor
  · obtain ⟨D, hd, hd'⟩ := chartHessian_directional hf z
    have hm : IsLocalMax (fun r ↦ f (p z r) + f (p (I • z) r)) 0 := by
      change ∀ᶠ r in 𝓝 0, f (p z r) + f (p (I • z) r) ≤ f (p z 0) + f (p (I • z) 0)
      rw [hp₀, hp₀]
      filter_upwards [hp z, hp (I • z)] with r h₁ h₂ using add_le_add h₁ h₂
    have h := second_deriv_nonpos_at_local_max hd hd' hm
    linarith only [h]
  · have hs := hf.isSymmSndFDerivAt (by simp)
    rw [chartHessian, dotProduct_leviMatrix]
    simp only [leviValue, hs.eq (I • z) z, sub_self, zero_div]

/-- KAWA §2.3, p. 7. At a local maximum the complex Hessian of a smooth
real function is negative semidefinite, and its trace is nonpositive for
every positive definite Hermitian metric. -/
theorem smooth_maximum {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ f)
    {x : X} (hx : IsLocalMax f x) :
    let e := chartAt (Fin n → ℂ) x
    let F := f ∘ e.symm
    let H := leviMatrix (fderiv ℝ (fderiv ℝ F) (e x))
    H ≤ 0 ∧
    (∀ v : Fin n → ℂ, extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ F y))
      (e x) ![v, Complex.I • v] ≤ 0) ∧
    ∀ g : Matrix (Fin n) (Fin n) ℂ, g.PosDef → (g⁻¹ * H).trace ≤ 0 := by
  have h := contMDiffAt_iff_source.mp ((hf x).of_le (m := 2) (by simp))
  rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at h
  have h₂ : ContDiffAt ℝ 2 (f ∘ (chartAt (Fin n → ℂ) x).symm)
      (chartAt (Fin n → ℂ) x x) := h
  have hm := chartHessian_nonpos h₂ hx
  refine ⟨hm, ?_, fun _ hg ↦ trace_inv_mul_nonpos hm hg⟩
  intro v
  have hq := (Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hm)).dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, Complex.nonpos_iff] at hq
  rw [extDeriv_dC_apply_I h₂]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hq.1

end KAWA
