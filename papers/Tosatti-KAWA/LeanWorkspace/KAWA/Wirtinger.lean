module

public import LeanWorkspace.KAWA.ChartHessian
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Wirtinger derivatives for KAWA §2.2

The real derivative in a complex direction and in its rotation determine
the two Wirtinger derivatives. For the metric matrices in this project,
the row index is antiholomorphic and the column index holomorphic.
-/

public section
namespace KAWA

open Complex Filter
open scoped Topology Matrix.Norms.Elementwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

/-- Holomorphic part of the real differential, evaluated on v. -/
@[expose] noncomputable def wirtinger (f : E → F) (x v : E) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f x v - I • fderiv ℝ f x (I • v))

/-- Antiholomorphic part of the real differential, evaluated on v. -/
@[expose] noncomputable def wirtingerBar (f : E → F) (x v : E) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f x v + I • fderiv ℝ f x (I • v))

section Postcompose

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G]
  {f : E → F} {x : E}

/-- Complex-linear postcomposition commutes with ∂. -/
theorem wirtinger_comp_clm (L : F →L[ℂ] G) (hf : DifferentiableAt ℝ f x) (v : E) :
    wirtinger (L ∘ f) x v = L (wirtinger f x v) := by
  have h : fderiv ℝ (L ∘ f) x = (L.restrictScalars ℝ).comp (fderiv ℝ f x) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [wirtinger, wirtinger, h, map_smul L, map_sub L, map_smul L]
  rfl

/-- Complex-linear postcomposition commutes with ∂̄. -/
theorem wirtingerBar_comp_clm (L : F →L[ℂ] G) (hf : DifferentiableAt ℝ f x) (v : E) :
    wirtingerBar (L ∘ f) x v = L (wirtingerBar f x v) := by
  have h : fderiv ℝ (L ∘ f) x = (L.restrictScalars ℝ).comp (fderiv ℝ f x) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [wirtingerBar, wirtingerBar, h, map_smul L, map_add L, map_smul L]
  rfl

end Postcompose

section Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {x : E}

theorem wirtinger_apply {A : E → Matrix ι κ ℂ} (hA : DifferentiableAt ℝ A x)
    (v : E) (i : ι) (j : κ) :
    wirtinger (fun y ↦ A y i j) x v = wirtinger A x v i j :=
  wirtinger_comp_clm (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap hA v

theorem wirtingerBar_apply {A : E → Matrix ι κ ℂ} (hA : DifferentiableAt ℝ A x)
    (v : E) (i : ι) (j : κ) :
    wirtingerBar (fun y ↦ A y i j) x v = wirtingerBar A x v i j :=
  wirtingerBar_comp_clm (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap hA v

theorem wirtinger_trace {A : E → Matrix ι ι ℂ} (hA : DifferentiableAt ℝ A x) (v : E) :
    wirtinger (fun y ↦ (A y).trace) x v = (wirtinger A x v).trace :=
  wirtinger_comp_clm (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap hA v

theorem wirtingerBar_trace {A : E → Matrix ι ι ℂ} (hA : DifferentiableAt ℝ A x) (v : E) :
    wirtingerBar (fun y ↦ (A y).trace) x v = (wirtingerBar A x v).trace :=
  wirtingerBar_comp_clm (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap hA v

end Matrix

section Second

variable {x : E}

/-- First derivative of a real-valued function after complexification. -/
theorem wirtinger_eq_ofReal {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (v : E) :
    wirtinger (fun z ↦ (f z : ℂ)) x v =
      (2 : ℂ)⁻¹ • ((fderiv ℝ f x v : ℂ) - I • (fderiv ℝ f x (I • v) : ℂ)) := by
  change wirtinger (ofRealCLM ∘ f) x v = _
  rw [wirtinger, (ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

variable [SMulCommClass ℝ ℂ F]

/-- The real differential of the holomorphic part, in any direction u. -/
theorem fderiv_wirtinger_apply {f : E → F} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ wirtinger f y v) x u =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) x u v - I • fderiv ℝ (fderiv ℝ f) x u (I • v)) := by
  let L : (E →L[ℝ] F) →L[ℝ] F :=
    (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ F v - I • ContinuousLinearMap.apply ℝ F (I • v))
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  change fderiv ℝ (L ∘ fderiv ℝ f) x u = _
  rw [(L.hasFDerivAt.comp x hd).fderiv]
  rfl

/-- The real differential of the antiholomorphic part. -/
theorem fderiv_wirtingerBar_apply {f : E → F} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ wirtingerBar f y v) x u =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) x u v + I • fderiv ℝ (fderiv ℝ f) x u (I • v)) := by
  let L : (E →L[ℝ] F) →L[ℝ] F :=
    (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ F v + I • ContinuousLinearMap.apply ℝ F (I • v))
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  change fderiv ℝ (L ∘ fderiv ℝ f) x u = _
  rw [(L.hasFDerivAt.comp x hd).fderiv]
  rfl

/-- A C² function has differentiable first Wirtinger derivatives. -/
theorem differentiableAt_wirtinger {f : E → F} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    DifferentiableAt ℝ (fun y ↦ wirtinger f y v) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  exact ((hd.clm_apply (differentiableAt_const v)).sub
    ((hd.clm_apply (differentiableAt_const (I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹

end Second

section Scalar

variable {x : E}

/-- The two mixed derivatives commute for a complex-valued C² function. -/
theorem wirtingerBar_wirtinger_comm {f : E → ℂ} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    wirtingerBar (fun y ↦ wirtinger f y v) x u =
      wirtinger (fun y ↦ wirtingerBar f y u) x v := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [wirtingerBar, fderiv_wirtinger_apply hf, fderiv_wirtinger_apply hf,
    wirtinger, fderiv_wirtingerBar_apply hf, fderiv_wirtingerBar_apply hf,
    hs.eq v u, hs.eq v (I • u), hs.eq (I • v) u, hs.eq (I • v) (I • u)]
  simp only [smul_eq_mul]
  ring

/-- Differentiate the complexified first derivative of a real function.
Only its values in a neighbourhood of x enter the calculation. -/
theorem fderiv_wirtinger_ofReal {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ wirtinger (fun z ↦ (f z : ℂ)) y v) x u =
      (2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) x u v : ℂ) -
        I • (fderiv ℝ (fderiv ℝ f) x u (I • v) : ℂ)) := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v) -
      I • ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (I • v)))
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have he : (fun y ↦ wirtinger (fun z ↦ (f z : ℂ)) y v) =ᶠ[𝓝 x] L ∘ fderiv ℝ f :=
    (hf.eventually (by simp)).mono fun _ h ↦ wirtinger_eq_ofReal (h.differentiableAt two_ne_zero) v
  rw [((L.hasFDerivAt.comp x hd).congr_of_eventuallyEq he).fderiv]
  rfl

end Scalar

/-- The Levi value is exactly ∂̄ in direction u of ∂ in direction v.
The two factors of one half account for the one quarter in the Hessian. -/
theorem leviValue_eq_wirtingerBar_wirtinger {ι : Type*} [Fintype ι]
    {f : (ι → ℂ) → ℝ} {x : ι → ℂ} (hf : ContDiffAt ℝ 2 f x) (u v : ι → ℂ) :
    leviValue (fderiv ℝ (fderiv ℝ f) x) u v =
      wirtingerBar (fun y ↦ wirtinger (fun z ↦ (f z : ℂ)) y v) x u := by
  rw [wirtingerBar, fderiv_wirtinger_ofReal hf, fderiv_wirtinger_ofReal hf]
  apply Complex.ext <;>
    simp only [leviValue, smul_eq_mul, ← div_eq_inv_mul, div_ofNat_re, div_ofNat_im,
      add_re, add_im, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im] <;> ring

/-- In matrix coordinates the row i is the ∂̄ index and the column j is
the ∂ index. The coefficient printed in the notes is indexed by j, i. -/
theorem leviMatrix_eq_wirtingerBar_wirtinger {n : ℕ}
    {f : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    leviMatrix (fderiv ℝ (fderiv ℝ f) x) i j =
      wirtingerBar (fun y ↦ wirtinger (fun z ↦ (f z : ℂ)) y (Pi.single j 1)) x (Pi.single i 1) :=
  leviValue_eq_wirtingerBar_wirtinger hf _ _

/-- The order ∂ⱼ ∂̄ᵢ used in the Ricci log determinant formula (2.2). -/
theorem leviMatrix_eq_wirtinger_wirtingerBar {n : ℕ}
    {f : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    leviMatrix (fderiv ℝ (fderiv ℝ f) x) i j =
      wirtinger (fun y ↦ wirtingerBar (fun z ↦ (f z : ℂ)) y (Pi.single i 1)) x (Pi.single j 1) := by
  have hc : ContDiffAt ℝ 2 (fun z ↦ (f z : ℂ)) x := ofRealCLM.contDiff.contDiffAt.comp x hf
  exact (leviMatrix_eq_wirtingerBar_wirtinger hf i j).trans
    (wirtingerBar_wirtinger_comm hc _ _)

end KAWA
