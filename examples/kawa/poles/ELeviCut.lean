module

public import LeanGeometry.KahlerRicciFlow.ParabolicSymbol
public import Mathlib.Analysis.Matrix.Order
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Levi inequality for a smooth convex cut of a real potential

A local calculation for truncating potentials in the study of the null
locus. The sign of the scalar second derivative is used only at the point
of evaluation. No monotonicity of the scalar function is required. -/

public section
namespace KAWA.CT
open Filter
open scoped ContDiff Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise

private theorem hessian_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) :
    fderiv ℝ (fderiv ℝ (χ ∘ f)) x =
      deriv χ (f x) • fderiv ℝ (fderiv ℝ f) x +
      deriv (deriv χ) (f x) • (fderiv ℝ f x).smulRight (fderiv ℝ f x) := by
  obtain ⟨hχ,hχ'⟩ := contDiff_infty_iff_deriv.mp hs
  have he : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 x] (deriv χ ∘ f) • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact ((hχ (f y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hχ'' := (hχ'.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  rw [he.fderiv_eq, (hχ''.smul hd).fderiv]
  congr 1
  ext v w
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, mul_assoc]

/-- The Levi matrix of a convex composition dominates the derivative times
the original Levi matrix in the Loewner order. -/
theorem levi_cut {n : ℕ} {f : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f x) {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ)
    (hc : 0 ≤ deriv (deriv χ) (f x)) :
    deriv χ (f x) • leviMatrix (fderiv ℝ (fderiv ℝ f) x) ≤
      leviMatrix (fderiv ℝ (fderiv ℝ (χ ∘ f)) x) := by
  have hpos : 0 ≤ leviMatrix ((fderiv ℝ f x).smulRight (fderiv ℝ f x)) := by
    rw [leviMatrix_covector_square]
    exact (Matrix.posSemidef_vecMulVec_star_self _).nonneg
  change _ ≤ leviCLM n (fderiv ℝ (fderiv ℝ (χ ∘ f)) x)
  rw [hessian_cut hf hs, map_add, map_smul, map_smul]
  exact le_add_of_nonneg_right (smul_nonneg hc hpos)

/-- Cut the difference of two potentials after a constant shift. This
is the nonlinear term in a smooth maximum of the two potentials. -/
theorem levi_cut_sub {n : ℕ} {f g : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (C : ℝ)
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hc : 0 ≤ deriv (deriv χ) (f x - g x + C)) :
    deriv χ (f x - g x + C) •
      (leviMatrix (fderiv ℝ (fderiv ℝ f) x) - leviMatrix (fderiv ℝ (fderiv ℝ g) x)) ≤
      leviMatrix (fderiv ℝ (fderiv ℝ (fun z ↦ χ (f z - g z + C))) x) := by
  let u := fun z ↦ f z - g z + C
  have hu : ContDiffAt ℝ 2 u x := (hf.sub hg).add contDiffAt_const
  have he : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
    unfold u
    rw [fderiv_add_const]
    exact fderiv_fun_sub (hy.differentiableAt two_ne_zero) (hz.differentiableAt two_ne_zero)
  have hl : leviMatrix (fderiv ℝ (fderiv ℝ u) x) =
      leviMatrix (fderiv ℝ (fderiv ℝ f) x) - leviMatrix (fderiv ℝ (fderiv ℝ g) x) := by
    rw [he.fderiv_eq (𝕜 := ℝ), fderiv_sub
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
    exact map_sub (leviCLM n) _ _
  rw [← hl]
  exact levi_cut hu hs hc

end KAWA.CT
