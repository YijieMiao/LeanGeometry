module

public import ELeviCut
import CTNormalLevi
import Mathlib.Tactic.Module

/-! # A common Levi lower bound for the smooth maximum of two local potentials

The two first-derivative weights sum to one. The remaining term in the
second derivative is positive semidefinite by the convex cut inequality. -/

public section
namespace KAWA.CT
open Filter
open scoped ContDiff Topology ComplexOrder MatrixOrder

variable {n : ℕ} {f g : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}

/-- Translating a potential by a real constant preserves its Levi matrix. -/
theorem levi_shift (hf : ContDiffAt ℝ 2 f x) (k : ℝ) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun z ↦ f z + k)) x) =
      leviMatrix (fderiv ℝ (fderiv ℝ f) x) := by
  have he : fderiv ℝ (fun z ↦ f z + k) =ᶠ[𝓝 x] fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.add_const k).fderiv
  rw [he.fderiv_eq (𝕜 := ℝ)]

/-- A smooth convex approximation to the positive part with slopes in
[0,1] preserves every common Levi lower bound of the two branches. -/
theorem levi_blend (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hn : ∀ z, 0 ≤ deriv χ z)
    (ho : ∀ z, deriv χ z ≤ 1) (hc : ∀ z, 0 ≤ deriv (deriv χ) z)
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ f) x))
    (hB : B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ g) x)) :
    B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ (fun z ↦ f z + χ (g z - f z))) x) := by
  let d := fun z ↦ χ (g z - f z)
  have hd : ContDiffAt ℝ 2 d x :=
    (hs.of_le (by simp)).contDiffAt.comp x (hg.sub hf)
  have hl := levi_cut_sub hg hf 0 hs (hc _)
  simp only [add_zero] at hl
  let t := deriv χ (g x - f x)
  have hw := add_le_add (smul_le_smul_of_nonneg_left hA (sub_nonneg.mpr (ho (g x - f x))))
    (smul_le_smul_of_nonneg_left hB (hn (g x - f x)))
  rw [← add_smul, sub_add_cancel, one_smul] at hw
  change B ≤ A + levi (fun z ↦ f z + d z) x
  rw [levi_add hf hd, ← add_assoc]
  refine hw.trans ?_
  calc
    (1-t) • (A + levi f x) + t • (A + levi g x) =
        A + levi f x + t • (levi g x - levi f x) := by module
    _ ≤ A + levi f x + levi d x := add_le_add le_rfl hl

end KAWA.CT
