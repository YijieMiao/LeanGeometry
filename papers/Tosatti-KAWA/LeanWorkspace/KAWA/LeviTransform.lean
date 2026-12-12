module

public import LeanWorkspace.KAWA.ChartHessian
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pullback of the Levi form by a holomorphic coordinate map

The real chain rule has a term involving the second derivative of the inner
map. Its contribution vanishes on taking the (1,1) part. No invertibility
of the coordinate map is needed for this calculation.
-/

public section

namespace KAWA

open Matrix Set Filter Complex
open scoped Topology ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : (ι → ℂ) → (κ → ℂ)} {f : (κ → ℂ) → ℝ} {a : ι → ℂ}

/-- Second derivative chain rule with the inner derivatives computed over ℂ. -/
theorem second_deriv_comp_complex (hf : ContDiffAt ℝ 2 f (F a)) (hF : ContDiffAt ℂ 2 F a)
    (v w : ι → ℂ) :
    fderiv ℝ (fderiv ℝ (f ∘ F)) a v w =
      fderiv ℝ f (F a) (fderiv ℂ (fderiv ℂ F) a v w) +
      fderiv ℝ (fderiv ℝ f) (F a) (fderiv ℂ F a v) (fderiv ℂ F a w) := by
  have hd := (hF.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hdF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  let R := ContinuousLinearMap.restrictScalarsL ℂ (ι → ℂ) (κ → ℂ) ℝ ℝ
  have h := (hdf.comp a hd).clm_comp (R.hasFDerivAt.comp a (hdF.restrictScalars ℝ))
  have he : fderiv ℝ (f ∘ F) =ᶠ[𝓝 a] fun x ↦ (fderiv ℝ f (F x)).comp (R (fderiv ℂ F x)) := by
    filter_upwards [hF.eventually (by simp),
      hd.continuousAt.tendsto.eventually (hf.eventually (by simp))] with x hx hy
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp x
      ((hx.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [(h.congr_of_eventuallyEq he).fderiv]
  rfl

/-- The full sesquilinear transformation law for the complex Hessian. -/
theorem leviValue_comp_complex (hf : ContDiffAt ℝ 2 f (F a)) (hF : ContDiffAt ℂ 2 F a)
    (v w : ι → ℂ) :
    leviValue (fderiv ℝ (fderiv ℝ (f ∘ F)) a) v w =
      leviValue (fderiv ℝ (fderiv ℝ f) (F a)) (fderiv ℂ F a v) (fderiv ℂ F a w) := by
  apply Complex.ext <;>
    simp only [leviValue, second_deriv_comp_complex hf hF, map_smul, _root_.smul_apply,
      smul_smul, I_mul_I, neg_one_smul, map_neg] <;> ring

variable [DecidableEq ι] [DecidableEq κ]

/-- The matrix transforms by `Jᴴ H J` in the antiholomorphic row convention. -/
theorem leviMatrix_comp_complex (hf : ContDiffAt ℝ 2 f (F a)) (hF : ContDiffAt ℂ 2 F a) :
    let J := LinearMap.toMatrix' (fderiv ℂ F a).toLinearMap
    leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ F)) a) =
      Jᴴ * leviMatrix (fderiv ℝ (fderiv ℝ f) (F a)) * J := by
  let J := LinearMap.toMatrix' (fderiv ℂ F a).toLinearMap
  have hJ : ∀ v, J *ᵥ v = fderiv ℂ F a v := LinearMap.toMatrix'_mulVec _
  let H := leviMatrix (fderiv ℝ (fderiv ℝ f) (F a))
  have he (v w : ι → ℂ) :
      star v ⬝ᵥ ((Jᴴ * H * J) *ᵥ w) =
        leviValue (fderiv ℝ (fderiv ℝ (f ∘ F)) a) v w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
      hJ, hJ, dotProduct_leviMatrix, leviValue_comp_complex hf hF]
  refine Matrix.ext fun i j ↦ ?_
  have h := he (Pi.single i 1) (Pi.single j 1)
  rw [Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one] at h
  exact h.symm

/-- The preferred chart Hessian can be computed in any overlapping chart
whose transition from the preferred chart is complex C² near the point. -/
theorem chartHessian_change {X : Type*} [TopologicalSpace X] [ChartedSpace (ι → ℂ) X]
    {φ : X → ℝ} {x : X} (e : OpenPartialHomeomorph X (κ → ℂ)) (hx : x ∈ e.source)
    (hφ : ContDiffAt ℝ 2 (φ ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x))
    (he : ContDiffAt ℝ 2 (φ ∘ e.symm) (e x))
    (htr : ContDiffAt ℂ 2 (e ∘ (chartAt (ι → ℂ) x).symm) (chartAt (ι → ℂ) x x)) :
    let c := chartAt (ι → ℂ) x
    let J := LinearMap.toMatrix' (fderiv ℂ (e ∘ c.symm) (c x)).toLinearMap
    chartHessian ι φ x hφ =
      Jᴴ * leviMatrix (fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x)) * J := by
  let c := chartAt (ι → ℂ) x
  have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source _ _)
  have hmem : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ e.source := by
    have ht := (c.continuousAt_symm (c.map_source (mem_chart_source _ x))).tendsto
    rw [hcx] at ht
    exact ht.eventually (e.open_source.eventually_mem hx)
  have heq : φ ∘ c.symm =ᶠ[𝓝 (c x)] (φ ∘ e.symm) ∘ (e ∘ c.symm) := by
    filter_upwards [hmem] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  have hpt : (e ∘ c.symm) (c x) = e x := congrArg e hcx
  have hs := leviMatrix_comp_complex (f := φ ∘ e.symm) (F := e ∘ c.symm) (a := c x)
    (by rw [hpt]; exact he) htr
  rw [← (heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), hpt] at hs
  exact hs

section Forms

open ContinuousAlternatingMap

/-- Conversion of a real differential to the one-form `dᶜ f`, normalized
so that `d dᶜ f = i ∂∂̄ f`. The input is the real covector `d f`. -/
@[expose] noncomputable def dC (ι : Type*) [Fintype ι] :
    ((ι → ℂ) →L[ℝ] ℝ) →L[ℝ] ((ι → ℂ) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let J : (ι → ℂ) →L[ℝ] (ι → ℂ) := I • ContinuousLinearMap.id ℝ _
  let R := (ContinuousLinearMap.compL ℝ (ι → ℂ) (ι → ℂ) ℝ).flip J
  let E : ((ι → ℂ) →L[ℝ] ℝ) ≃ₗᵢ[ℝ] ((ι → ℂ) [⋀^Fin 1]→L[ℝ] ℝ) :=
    ofSubsingletonLIE (0 : Fin 1)
  E.toContinuousLinearEquiv.toContinuousLinearMap.comp ((-1 / 2 : ℝ) • R)

omit [DecidableEq ι] in
theorem dC_apply (D : (ι → ℂ) →L[ℝ] ℝ) (v : Fin 1 → (ι → ℂ)) :
    dC ι D v = (-1 / 2 : ℝ) * D (I • v 0) := rfl

omit [DecidableEq ι] in
/-- In the convention of the notes the real two-form associated to the
complex Hessian is twice the imaginary part of its sesquilinear form. -/
theorem extDeriv_dC_eq {g : (ι → ℂ) → ℝ} (hg : ContDiffAt ℝ 2 g a) (u v : ι → ℂ) :
    extDeriv (fun y ↦ dC ι (fderiv ℝ g y)) a ![u, v] =
      2 * (leviValue (fderiv ℝ (fderiv ℝ g) a) u v).im := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have h := (dC ι).hasFDerivAt.comp a hd
  rw [extDeriv, ← Function.comp_def (dC ι), h.fderiv, alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  simp only [ContinuousLinearMap.comp_apply, dC_apply, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_one_smul, Fin.removeNth_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (-1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) a u (I • v)
    + -((-1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) a v (I • u)) = _
  have hs := hg.isSymmSndFDerivAt (by simp)
  rw [hs.eq v (I • u)]
  simp only [leviValue]
  ring

omit [DecidableEq ι] in
/-- The chartwise real two-form obtained from `dᶜ` is closed for C³ potentials. -/
theorem extDeriv_extDeriv_dC {g : (ι → ℂ) → ℝ} (hg : ContDiff ℝ 3 g) :
    extDeriv (extDeriv (fun y ↦ dC ι (fderiv ℝ g y))) = 0 := by
  have hd := hg.fderiv_right (m := 2) (by norm_num)
  exact extDeriv_extDeriv ((dC ι).contDiff.comp hd) (by simp)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Pulling back a real `ddᶜ` form through a holomorphic chart map gives
the `ddᶜ` form of the pulled-back function. -/
theorem extDeriv_dC_comp_complex (hf : ContDiffAt ℝ 2 f (F a)) (hF : ContDiffAt ℂ 2 F a)
    (u v : ι → ℂ) :
    extDeriv (fun y ↦ dC ι (fderiv ℝ (f ∘ F) y)) a ![u, v] =
      extDeriv (fun y ↦ dC κ (fderiv ℝ f y)) (F a) ![fderiv ℂ F a u, fderiv ℂ F a v] := by
  rw [extDeriv_dC_eq (hf.comp a (hF.restrict_scalars ℝ)), extDeriv_dC_eq hf,
    leviValue_comp_complex hf hF]

omit [DecidableEq ι] in
/-- The exterior derivative of the two-form vanishes at every point of
C³ regularity. No global extension of the potential is required. -/
theorem extDeriv_extDeriv_dC_at {g : (ι → ℂ) → ℝ} (hg : ContDiffAt ℝ 3 g a) :
    extDeriv (extDeriv (fun y ↦ dC ι (fderiv ℝ g y))) a = 0 := by
  have hd := hg.fderiv_right (m := 2) (by norm_num)
  exact extDeriv_extDeriv_apply ((dC ι).contDiff.contDiffAt.comp a hd) (by simp)

/-- Evaluation on a complex line, with the factor two of the form
`i ∑ Hᵢⱼ dzⱼ ∧ d z̄ᵢ` in the notes. -/
theorem extDeriv_dC_apply_I {g : (ι → ℂ) → ℝ} (hg : ContDiffAt ℝ 2 g a) (u : ι → ℂ) :
    extDeriv (fun y ↦ dC ι (fderiv ℝ g y)) a ![u, I • u] =
      2 * (star u ⬝ᵥ (leviMatrix (fderiv ℝ (fderiv ℝ g) a) *ᵥ u)).re := by
  rw [extDeriv_dC_eq hg, dotProduct_leviMatrix]
  simp only [leviValue, smul_smul, I_mul_I, neg_one_smul, map_neg]
  ring

/-- Positivity of the Levi matrix gives strict positivity of the
corresponding real form on every nonzero complex direction. -/
theorem extDeriv_dC_apply_I_pos {g : (ι → ℂ) → ℝ} (hg : ContDiffAt ℝ 2 g a)
    (hp : (leviMatrix (fderiv ℝ (fderiv ℝ g) a)).PosDef)
    {u : ι → ℂ} (hu : u ≠ 0) :
    0 < extDeriv (fun y ↦ dC ι (fderiv ℝ g y)) a ![u, I • u] := by
  rw [extDeriv_dC_apply_I hg]
  exact mul_pos zero_lt_two (hp.re_dotProduct_pos hu)

/-- Equivalence between positive definiteness and positivity of the
associated alternating form on all complex lines. -/
theorem posDef_leviMatrix_iff {g : (ι → ℂ) → ℝ} (hg : ContDiffAt ℝ 2 g a) :
    (leviMatrix (fderiv ℝ (fderiv ℝ g) a)).PosDef ↔
      ∀ u : ι → ℂ, u ≠ 0 → 0 < extDeriv (fun y ↦ dC ι (fderiv ℝ g y)) a ![u, I • u] := by
  refine ⟨fun hp _ hu ↦ extDeriv_dC_apply_I_pos hg hp hu, ?_⟩
  intro h
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_leviMatrix hg) ?_
  intro u hu
  have hp := h u hu
  rw [extDeriv_dC_apply_I hg] at hp
  apply Complex.pos_iff.mpr
  constructor
  · exact pos_of_mul_pos_right hp (by norm_num)
  · have hs := hg.isSymmSndFDerivAt (by simp)
    rw [dotProduct_leviMatrix]
    simp only [leviValue, hs.eq (I • u) u, sub_self, zero_div]

/-- Local normalization for §2.2. With `g` the log of the volume density,
the left side is the local Ricci form divided by `2π`. -/
theorem normalized_neg_extDeriv_dC {g : (ι → ℂ) → ℝ} (hg : ContDiffAt ℝ 2 g a)
    (u v : ι → ℂ) :
    ((2 * Real.pi)⁻¹ • (-extDeriv (fun y ↦ dC ι (fderiv ℝ g y)) a)) ![u, v] =
      -(star u ⬝ᵥ (leviMatrix (fderiv ℝ (fderiv ℝ g) a) *ᵥ v)).im / Real.pi := by
  change (2 * Real.pi)⁻¹ * (-(extDeriv (fun y ↦ dC ι (fderiv ℝ g y)) a ![u, v])) = _
  rw [extDeriv_dC_eq hg, dotProduct_leviMatrix]
  field_simp

end Forms

end KAWA
