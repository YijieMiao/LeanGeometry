module

public import LeanWorkspace.KAWA.MetricTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring

/-!
# The complex gradient identity in KAWA §2.3

For a real function, the (1,0) differential is the complex-linear part of df.
Its conjugate is the (0,1) part. The real alternating form df ∧ dᶜf agrees with
i ∂f ∧ ∂̄f and is globally a smooth real (1,1) form, without a closedness assumption.
-/

public section
namespace KAWA

open Matrix Complex ContinuousAlternatingMap Filter
open scoped Manifold ContDiff ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)

/-- The complex-linear part of a real covector on the complex model. -/
@[expose] noncomputable def holomorphicPart (D : Cov) : V →ₗ[ℂ] ℂ where
  toFun v := ⟨D v / 2, -D (I • v) / 2⟩
  map_add' u v := by
    apply Complex.ext <;> simp only [smul_add, map_add, add_re, add_im] <;> ring
  map_smul' c v := by
    have h : c • v = c.re • v + c.im • (I • v) := by
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
      rw [← mul_assoc, ← add_mul, re_add_im]
    rw [h, smul_add, smul_comm I c.re, smul_comm I c.im, smul_smul, I_mul_I,
      neg_one_smul]
    simp only [map_add, D.map_smul, map_neg]
    apply Complex.ext <;> simp only [smul_eq_mul, RingHom.id_apply, mul_re, mul_im] <;> ring

/-- The sum of the (1,0) and (0,1) parts is the original real covector. -/
theorem holomorphicPart_add_star (D : Cov) (v : V) :
    holomorphicPart D v + star (holomorphicPart D v) = (D v : ℂ) := by
  apply Complex.ext <;> simp only [holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.star_def, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im] <;> ring

/-- The Wirtinger derivatives of a real function, applied here to its local differential. -/
@[expose] noncomputable def partialCoeffs (D : Cov) : V :=
  fun i ↦ holomorphicPart D (Pi.single i 1)

theorem partialCoeffs_dotProduct (D : Cov) (v : V) :
    partialCoeffs D ⬝ᵥ v = holomorphicPart D v := by
  have h := congrArg (holomorphicPart D) ((Pi.basisFun ℂ (Fin n)).sum_repr v)
  rw [dotProduct_comm]
  simpa only [partialCoeffs, dotProduct, _root_.map_sum, _root_.map_smul, Pi.basisFun_repr,
    Pi.basisFun_apply, smul_eq_mul] using h

theorem partialCoeffs_eq_zero_iff (D : Cov) : partialCoeffs D = 0 ↔ D = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ Complex.ofReal_injective ?_
    rw [← holomorphicPart_add_star, ← partialCoeffs_dotProduct, h, zero_dotProduct]
    simp
  intro h
  subst D
  funext i
  apply Complex.ext <;>
    simp [partialCoeffs, holomorphicPart]

/-- Alternation of the tensor product of df and dᶜf. -/
@[expose] noncomputable def gradientWedge (D : Cov) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatizeUncurryFin (D.smulRight (dC (Fin n) D))

theorem gradientWedge_apply (D : Cov) (u v : V) :
    gradientWedge D ![u,v] = D u * (-1 / 2 * D (I • v)) - D v * (-1 / 2 * D (I • u)) := by
  rw [gradientWedge, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    dC_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Fin.removeNth_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, sub_eq_add_neg]
  rfl

/-- The exact equality with i ∂f ∧ ∂̄f on pairs of real tangent vectors. -/
theorem gradientWedge_complex (D : Cov) (u v : V) :
    (gradientWedge D ![u,v] : ℂ) =
      I * (holomorphicPart D u * star (holomorphicPart D v) -
        holomorphicPart D v * star (holomorphicPart D u)) := by
  rw [gradientWedge_apply]
  apply Complex.ext <;>
    simp only [holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk, ofReal_re, ofReal_im,
      I_im, I_re, Complex.star_def, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im] <;> ring

theorem gradientWedge_matrix (D : Cov) (u v : V) :
    gradientWedge D ![u,v] =
      2 * (star u ⬝ᵥ (vecMulVec (star (partialCoeffs D)) (partialCoeffs D) *ᵥ v)).im := by
  have h (p : V) : vecMulVec (star p) p *ᵥ v = (p ⬝ᵥ v) • star p := by
    rw [vecMulVec_mulVec]
    funext i
    exact mul_comm _ _
  rw [h, dotProduct_smul, star_dotProduct_star, partialCoeffs_dotProduct,
    partialCoeffs_dotProduct, gradientWedge_apply]
  simp only [smul_eq_mul, holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.star_def, mul_im, conj_re, conj_im]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "Smooth" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The real alternating two-form associated to the complex gradient. -/
@[expose] noncomputable def gradientForm (φ : Smooth) : RawForm n X :=
  fun e z ↦ gradientWedge (fderiv ℝ (φ ∘ e.val.symm) z)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Smoothness, type and compatibility on all chart overlaps. -/
theorem gradientForm_isReal11 (φ : Smooth) : IsReal11 (gradientForm φ) := by
  constructor
  · intro e z hz
    let D := fderiv ℝ (φ ∘ e.val.symm)
    let p := partialCoeffs (D z)
    have hd : ContDiffAt ℝ ∞ D z := (smooth_in_chart φ e hz).fderiv_right (by simp)
    refine ⟨?_, vecMulVec (star p) p, ?_, gradientWedge_matrix (D z)⟩
    · have hc := (dC (Fin n)).contDiff.contDiffAt.comp z hd
      exact (alternatizeUncurryFinCLM ℝ V ℝ (n := 1)).contDiff.contDiffAt.comp z
        (hd.smulRight hc)
    · rw [IsHermitian, conjTranspose_vecMulVec, star_star]
  intro e f z hz hx u v
  let F := f.val ∘ e.val.symm
  have hF : HasFDerivAt F ((fderiv ℂ F z).restrictScalars ℝ) z :=
    ((chart_change_contDiffAt e f hz hx).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hφ : DifferentiableAt ℝ (φ ∘ f.val.symm) (F z) :=
    (smooth_in_chart φ f (f.val.map_source hx)).differentiableAt (by simp)
  have he : φ ∘ e.val.symm =ᶠ[𝓝 z] (φ ∘ f.val.symm) ∘ F := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (f.val.open_source.eventually_mem hx)] with y hy
    simp only [F, Function.comp_apply, f.val.left_inv hy]
  rw [gradientForm, gradientForm, gradientWedge_apply, gradientWedge_apply,
    he.fderiv_eq (𝕜 := ℝ), (hφ.hasFDerivAt.comp z hF).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    _root_.map_smul, F, Function.comp_apply]

/-- In the convention of the article this is the matrix
with entries ∂ᵢφ · conj(∂ⱼφ), transposed to conjugate-row notation. -/
theorem gradientForm_matrix (φ : Smooth) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let p := partialCoeffs (fderiv ℝ (φ ∘ e.val.symm) z)
    formMatrix (gradientForm φ) e z = vecMulVec (star p) p :=
  hermitian_matrix_unique ((gradientForm_isReal11 φ).matrix_eval e hz).2
    (gradientWedge_matrix (fderiv ℝ (φ ∘ e.val.symm) z))

variable [T2Space X] [CompactSpace X] {w : ↥(closedForms n X)}

/-- Squared dual Hermitian norm of the complex-linear differential, first
computed directly in the distinguished chart, without using the trace. -/
@[expose] noncomputable def gradientNormSq (_hw : IsKahler w) (φ : Smooth) (x : X) : ℝ :=
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  let z := e.val x
  let p := partialCoeffs (fderiv ℝ (φ ∘ e.val.symm) z)
  (p ⬝ᵥ ((metricMatrix w e z)⁻¹ *ᵥ star p)).re

/-- Trace of i ∂f ∧ ∂̄f evaluated as the dual metric pairing in any chart. -/
theorem gradientForm_trace (hw : IsKahler w) (φ : Smooth) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    let p := partialCoeffs (fderiv ℝ (φ ∘ e.val.symm) z)
    (realFormTrace hw (gradientForm_isReal11 φ) (e.val.symm z) : ℂ) =
      p ⬝ᵥ ((metricMatrix w e z)⁻¹ *ᵥ star p) := by
  rw [realFormTrace_apply hw _ e hz, gradientForm_matrix φ e hz,
    mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- KAWA p. 7, trace of the gradient form equals the squared norm. -/
theorem trace_gradientForm_eq_normSq (hw : IsKahler w) (φ : Smooth) (x : X) :
    realFormTrace hw (gradientForm_isReal11 φ) x = gradientNormSq hw φ x := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := gradientForm_trace hw φ e (e.val.map_source hx)
  rw [e.val.left_inv hx] at h
  have hr := congrArg Complex.re h
  exact hr

/-- In particular the norm computed in the distinguished chart gives the same
value as the explicit sum in every chart. -/
theorem gradientNormSq_coordinates (hw : IsKahler w) (φ : Smooth) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    let p := partialCoeffs (fderiv ℝ (φ ∘ e.val.symm) z)
    (gradientNormSq hw φ (e.val.symm z) : ℂ) =
      ∑ i, ∑ j, (metricMatrix w e z)⁻¹ i j * p i * star (p j) := by
  intro p
  rw [← trace_gradientForm_eq_normSq, realFormTrace_coordinates hw _ e hz,
    gradientForm_matrix φ e hz]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [transpose_apply, vecMulVec_apply, Pi.star_apply, mul_assoc, mul_comm (star _)]

theorem gradientNormSq_smooth (hw : IsKahler w) (φ : Smooth) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (gradientNormSq hw φ) := by
  rw [← funext (trace_gradientForm_eq_normSq hw φ)]
  exact (realFormTrace hw (gradientForm_isReal11 φ)).contMDiff

/-- Nonnegativity and the equality case at every point of every chart. -/
theorem gradientNormSq_nonneg_and_eq_zero (hw : IsKahler w) (φ : Smooth)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    0 ≤ gradientNormSq hw φ (e.val.symm z) ∧
    (gradientNormSq hw φ (e.val.symm z) = 0 ↔ fderiv ℝ (φ ∘ e.val.symm) z = 0) := by
  let p := partialCoeffs (fderiv ℝ (φ ∘ e.val.symm) z)
  have h : gradientNormSq hw φ (e.val.symm z) =
      (p ⬝ᵥ ((metricMatrix w e z)⁻¹ *ᵥ star p)).re := by
    rw [← trace_gradientForm_eq_normSq]
    have hr := congrArg Complex.re (gradientForm_trace hw φ e hz)
    exact hr
  rw [h, ← partialCoeffs_eq_zero_iff]
  change 0 ≤ _ ∧ (_ ↔ p = 0)
  by_cases hp : p = 0
  · simp [hp]
  have hpos := (metricMatrix_posDef hw e hz).inv.dotProduct_mulVec_pos (star_ne_zero.mpr hp)
  rw [star_star] at hpos
  have hr := (Complex.pos_iff.mp hpos).1
  exact ⟨hr.le, iff_of_false hr.ne' hp⟩

end KAWA
