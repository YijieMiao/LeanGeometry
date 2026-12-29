module

public import LeanGeometry.Geometry.Complex.LeviTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# The normal quadratic potential in Collins–Tosatti (3.2)

In a split complex chart, the normal coordinates take values in a complex
inner product space. A direct real Hessian calculation fixes the coefficient
of their squared norm in the KAWA Levi matrix convention. The formulas are
pointwise on the smooth locus and impose no bounds at singular points.
-/

public section
noncomputable section
namespace KAWA.CT
open Matrix Set Filter Complex
open scoped ContDiff Topology MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => (ι → ℂ)
local notation "W" => (κ → ℂ)
local notation "M" => Matrix ι ι ℂ
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ

/-- Real part of a matrix on a complex line in the chart. -/
@[expose] def lineValue (H : M) (v : V) : ℝ := (star v ⬝ᵥ H *ᵥ v).re

theorem lineValue_add (H G : M) (v : V) :
    lineValue (H + G) v = lineValue H v + lineValue G v := by
  rw [lineValue, add_mulVec, dotProduct_add, add_re]
  rfl

theorem lineValue_smul (H : M) (r : ℝ) (v : V) :
    lineValue (r • H) v = r * lineValue H v := by
  rw [lineValue, smul_mulVec, dotProduct_smul, smul_re]
  rfl

theorem lineValue_smul_right (H : M) (r : ℝ) (v : V) :
    lineValue H (r • v) = r ^ 2 * lineValue H v := by
  rw [lineValue, star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_re, smul_re, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
  rfl

theorem le_of_lineValue_le {H G : M} (hH : H.IsHermitian) (hG : G.IsHermitian)
    (h : ∀ v, lineValue H v ≤ lineValue G v) : H ≤ G := by
  have hd := hG.sub hH
  refine Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg hd fun v ↦ ?_)
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · rw [sub_mulVec, dotProduct_sub, sub_re]
    exact sub_nonneg.mpr (h v)
  · apply Eq.symm
    apply Complex.conj_eq_iff_im.mp
    have hs := Matrix.star_dotProduct v ((G - H) *ᵥ v)
    rw [star_mulVec, hd.eq, ← dotProduct_mulVec] at hs
    exact hs.symm

theorem continuousAt_lineValue {X : Type*} [TopologicalSpace X] {H : X → M}
    {v : X → V} {x : X} (hH : ContinuousAt H x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ lineValue (H y) (v y)) x := by
  have hc : Continuous (fun p : M × V ↦ lineValue p.1 p.2) := by
    unfold lineValue
    apply Complex.continuous_re.comp
    apply Continuous.dotProduct continuous_snd.star
    apply continuous_pi
    intro i
    exact Continuous.dotProduct ((continuous_apply i).comp continuous_fst) continuous_snd
  exact hc.continuousAt.comp (hH.prodMk_nhds hv)

variable [DecidableEq ι] [DecidableEq κ]

/-- The usual chart Levi matrix of a real function. -/
@[expose] def levi (f : V → ℝ) (x : V) : M := leviMatrix (fderiv ℝ (fderiv ℝ f) x)

private def leviLinear : B →L[ℝ] M :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := B) (F' := M) {
    toFun := leviMatrix
    map_add' := by
      intro a b
      refine Matrix.ext fun i j ↦ ?_
      apply Complex.ext <;>
        simp only [leviMatrix, Matrix.of_apply, Matrix.add_apply, add_re, add_im,
          leviValue, _root_.add_apply] <;> ring
    map_smul' := by
      intro r a
      refine Matrix.ext fun i j ↦ ?_
      apply Complex.ext <;>
        simp only [leviMatrix, Matrix.of_apply, Matrix.smul_apply, smul_re, smul_im,
          leviValue, _root_.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  }

theorem continuousAt_levi {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (levi f) x := by
  have h₂ := ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  exact (leviLinear (ι := ι)).continuous.continuousAt.comp h₂

theorem levi_add {f g : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    levi (fun y ↦ f y + g y) x = levi f x + levi g x := by
  have he : fderiv ℝ (fun y ↦ f y + g y) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
    exact fderiv_fun_add (hy.differentiableAt two_ne_zero) (hz.differentiableAt two_ne_zero)
  unfold levi
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_add
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  exact map_add (leviLinear (ι := ι)) _ _

theorem lineValue_levi_comp (P : V →L[ℂ] W) {f : W → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f (P x)) (v : V) :
    lineValue (levi (f ∘ P) x) v = lineValue (levi f (P x)) (P v) := by
  unfold lineValue levi
  rw [dotProduct_leviMatrix, dotProduct_leviMatrix,
    leviValue_comp_complex (F := P) hf P.contDiff.contDiffAt, P.fderiv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq ι] in
/-- The real Hessian of the normal correction in the chart. -/
theorem normal_hessian (N : V →L[ℂ] E) (A : ℝ) (x v w : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ A * ‖N y‖ ^ 2)) x v w =
      A * (2 * (inner ℂ (N v) (N w)).re) := by
  let := InnerProductSpace.rclikeToReal ℂ E
  let T := N.restrictScalars ℝ
  let D := ((ContinuousLinearMap.compL ℝ (ι → ℂ) E ℝ).flip T).comp ((innerSL ℝ).comp T)
  have he : fderiv ℝ (fun y ↦ A * ‖N y‖ ^ 2) = ⇑(A • ((2 : ℕ) • D)) := by
    funext y
    exact ((T.hasFDerivAt (x := y)).norm_sq.fun_const_smul A).fderiv
  rw [he, ContinuousLinearMap.fderiv]
  change A * ((2 : ℕ) • (inner ℂ (N v) (N w)).re) = _
  rw [two_smul, two_mul]

/-- The complex Hessian of the normal correction. The coefficient is exactly
`A` because the two real directional Hessians are averaged with weight 1/4. -/
theorem lineValue_levi_normal (N : V →L[ℂ] E) (A : ℝ) (x v : V) :
    lineValue (levi (fun y ↦ A * ‖N y‖ ^ 2) x) v = A * ‖N v‖ ^ 2 := by
  rw [lineValue, levi, dotProduct_leviMatrix]
  have hi (p : E) : (inner ℂ p p).re = ‖p‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) p
  simp only [leviValue, normal_hessian, hi, map_smul,
    norm_smul, norm_I, one_mul]
  ring

end KAWA.CT
