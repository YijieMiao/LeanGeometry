module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Adding a symmetric quadratic form to the square of a scalar equation -/

public section
noncomputable section
namespace KAWA.Elliptic
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℝ}

/-- On the zero set of a smooth equation the first variation comes
entirely from the quadratic form. At a zero at the origin, the Hessian
also sees the square of the linearized equation. -/
theorem square_energy (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hb : ∀ x y, B x y = B y x) :
    ∃ Ψ : V → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ x, F x = 0 → fderiv ℝ Ψ x = B x) ∧
      ∀ y, fderiv ℝ (fderiv ℝ Ψ) 0 y y = (fderiv ℝ F 0 y)^2 + B y y := by
  let Ψ := fun x ↦ (F x * F x + B x x) * (2 : ℝ)⁻¹
  have hΨ : ContDiff ℝ ∞ Ψ :=
    ((hF.mul hF).add (B.contDiff.clm_apply contDiff_id)).mul contDiff_const
  have hd (x : V) := ((hF.differentiable (by simp)) x).hasFDerivAt
  have hgrad : fderiv ℝ Ψ = F • fderiv ℝ F + ⇑B := by
    funext x
    have h := (((hd x).mul (hd x)).add
      (B.hasFDerivAt.clm_apply (hasFDerivAt_id x))).mul_const (2 : ℝ)⁻¹
    refine h.fderiv.trans ?_
    ext y
    simp only [Pi.add_apply, Pi.smul_apply', smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, id_eq, smul_eq_mul, hb y x]
    ring
  refine ⟨Ψ,hΨ,fun x hx ↦ ?_,fun y ↦ ?_⟩
  · rw [hgrad, Pi.add_apply, Pi.smul_apply', hx, zero_smul, zero_add]
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have h := ((hd 0).smul ((hD.differentiable (by simp)) 0).hasFDerivAt).add B.hasFDerivAt
  rw [hgrad, h.fderiv, h0, zero_smul, zero_add, add_apply, ContinuousLinearMap.smulRight_apply,
    add_apply, smul_apply, smul_eq_mul, sq]

end KAWA.Elliptic
