module

public import LeanWorkspace.KAWA.MetricDensity
public import LeanWorkspace.KAWA.GlobalPotential
public import LeanWorkspace.KAWA.ChartMaximum
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Trace and complex Laplacian, KAWA §2.3

The form being traced need not be closed. We first construct the smooth
global trace in that generality, and then specialize the construction to a
linear operator on closed forms. The metric is Kähler throughout.
-/

public section
namespace KAWA

open Matrix Complex Filter IsManifold
open scoped Manifold ContDiff ComplexOrder Topology MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Real smooth (1,1) forms, without a closedness condition. Only chart values
inside the open targets matter. The overlap condition is pullback of two-forms. -/
@[expose] def IsReal11 (a : RawForm n X) : Prop :=
  (∀ (e : Chart n X) z, z ∈ e.val.target →
    ContDiffAt ℝ ∞ (a e) z ∧ ∃ A : Mat, A.IsHermitian ∧
      ∀ u v : V, a e z ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im) ∧
  ∀ (e f : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ f.val.source → ∀ u v : V,
    a e z ![u,v] = a f (f.val (e.val.symm z))
      ![fderiv ℂ (f.val ∘ e.val.symm) z u, fderiv ℂ (f.val ∘ e.val.symm) z v]

theorem closedForm_isReal11 (a : ↥(closedForms n X)) : IsReal11 a.val :=
  ⟨fun e z hz ↦ ⟨(a.property.2.1 e z hz).1, (a.property.2.1 e z hz).2.2⟩, a.property.2.2⟩

/-- Coefficients of an arbitrary real two-form, in the convention of `metricMatrix`. -/
@[expose] noncomputable def formMatrix (a : RawForm n X) (e : Chart n X) (z : V) : Mat :=
  Matrix.of fun i j ↦
    ((a e z ![Pi.single i 1, I • Pi.single j 1] / 2 : ℝ) : ℂ) +
    ((a e z ![Pi.single i 1, Pi.single j 1] / 2 : ℝ) : ℂ) * I

theorem formMatrix_closed (a : ↥(closedForms n X)) (e : Chart n X) (z : V) :
    formMatrix a.val e z = metricMatrix a e z := rfl

theorem formMatrix_add (a b : RawForm n X) (e : Chart n X) (z : V) :
    formMatrix (a + b) e z = formMatrix a e z + formMatrix b e z := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [formMatrix, of_apply, Matrix.add_apply, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, add_div, ofReal_add, add_mul]
  exact add_add_add_comm _ _ _ _

theorem formMatrix_smul (c : ℝ) (a : RawForm n X) (e : Chart n X) (z : V) :
    formMatrix (c • a) e z = c • formMatrix a e z := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [formMatrix, of_apply, Matrix.smul_apply, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.real_smul, mul_div_assoc,
    ofReal_mul, mul_add, mul_assoc]

theorem metricMatrix_add (a b : ↥(closedForms n X)) (e : Chart n X) (z : V) :
    metricMatrix (a + b) e z = metricMatrix a e z + metricMatrix b e z :=
  formMatrix_add a.val b.val e z

theorem metricMatrix_smul (c : ℝ) (a : ↥(closedForms n X)) (e : Chart n X) (z : V) :
    metricMatrix (c • a) e z = c • metricMatrix a e z :=
  formMatrix_smul c a.val e z

variable {a : RawForm n X}

/-- The recovered matrix is the unique coefficient matrix in every chart. -/
theorem IsReal11.matrix_eval (ha : IsReal11 a) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (formMatrix a e z).IsHermitian ∧
      ∀ u v : V, a e z ![u,v] = 2 * (star u ⬝ᵥ (formMatrix a e z *ᵥ v)).im := by
  obtain ⟨A, hA, h⟩ := (ha.1 e z hz).2
  have he : formMatrix a e z = A := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [formMatrix, of_apply, h, mulVec_smul, dotProduct_smul, smul_eq_mul,
      I_mul_im, Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one,
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact Complex.re_add_im _
  rw [he]
  exact ⟨hA, h⟩

/-- Equivalence with the coordinate expression i ∑ Aᵢⱼ dzᵢ ∧ dżⱼ for any
fixed Hermitian matrix in the printed order of indices. -/
theorem formMatrix_wedge_iff (B : V [⋀^Fin 2]→L[ℝ] ℝ) {A : Mat} (hA : A.IsHermitian) :
    (∀ u v : V, B ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im) ↔
    ∀ u v : V, (B ![u,v] : ℂ) =
      I * (∑ i, ∑ j, Aᵀ i j * (u i * star (v j) - v i * star (u j))) := by
  simp only [hermitian_wedge_eval hA, Complex.ofReal_inj]

theorem IsReal11.matrix_change (ha : IsReal11 a) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
    formMatrix a e z = Jᴴ * formMatrix a f (f.val (e.val.symm z)) * J := by
  intro J
  have hJ : ∀ v : V, J *ᵥ v = fderiv ℂ (f.val ∘ e.val.symm) z v :=
    LinearMap.toMatrix'_mulVec _
  refine hermitian_matrix_unique (ha.matrix_eval e hz).2 fun u v ↦ ?_
  rw [ha.2 e f z hz hx, (ha.matrix_eval f (f.val.map_source hx)).2,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ]

theorem IsReal11.entry_smooth (ha : IsReal11 a) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ formMatrix a e y i j) z := by
  have h (v : V) : ContDiffAt ℝ ∞
      (fun y ↦ ((a e y ![Pi.single i 1,v] / 2 : ℝ) : ℂ)) z := by
    have he : ContDiffAt ℝ ∞ (fun y ↦ a e y ![Pi.single i 1,v]) z :=
      (ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single i 1,v]).contDiff.contDiffAt.comp z
        (ha.1 e z hz).1
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (he.div_const 2)
  exact (h (I • Pi.single j 1)).add ((h (Pi.single j 1)).mul contDiffAt_const)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The matrix of `i ∂∂̄ φ` is the Levi matrix of the ordinary chart representative. -/
theorem metricMatrix_ddC (φ : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    metricMatrix (ddC n X φ) e z =
      leviMatrix (fderiv ℝ (fderiv ℝ (φ ∘ e.val.symm)) z) := by
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [ddC_apply φ e hz, extDeriv_dC_eq ((smooth_in_chart φ e hz).of_le (by simp)),
    dotProduct_leviMatrix]

variable [T2Space X] [CompactSpace X] {w : ↥(closedForms n X)}

/-- Smooth entries of the inverse metric on each chart target. -/
theorem metricMatrix_inv_smooth (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y)⁻¹ i j) z := by
  have hinv := (metricMatrix_det_contDiffAt w e hz).inv (metricMatrix_posDef hw e hz).det_pos.ne'
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_apply]
  refine hinv.mul ?_
  simp only [det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun k _ ↦ ?_)
  by_cases h : σ k = j
  · simp only [updateRow_apply, h, ite_true]
    exact contDiffAt_const
  simp only [updateRow_apply, ite_eq_right h]
  exact metricMatrix_entry_smooth w e hz (σ k) k

/-- Reality uses Hermitian symmetry and cyclicity, not commutation of the two matrices. -/
theorem form_trace_real (hw : IsKahler w) (ha : IsReal11 a) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (((metricMatrix w e z)⁻¹ * formMatrix a e z).trace.re : ℂ) =
      ((metricMatrix w e z)⁻¹ * formMatrix a e z).trace := by
  refine Complex.ext (ofReal_re _) (Complex.conj_eq_iff_im.mp ?_).symm
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    (ha.matrix_eval e hz).1.eq, (metricMatrix_posDef hw e hz).inv.isHermitian.eq,
    trace_mul_comm]

/-- Coordinate independence of the relative trace for arbitrary real (1,1) forms. -/
theorem form_trace_change (hw : IsKahler w) (ha : IsReal11 a) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    ((metricMatrix w e z)⁻¹ * formMatrix a e z).trace =
      ((metricMatrix w f (f.val (e.val.symm z)))⁻¹ *
        formMatrix a f (f.val (e.val.symm z))).trace := by
  let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := by
    have h := (metricMatrix_posDef hw e hz).det_pos.ne'
    rw [metricMatrix_change w e f hz hx, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  rw [metricMatrix_change w e f hz hx, ha.matrix_change e f hz hx]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ', ← Matrix.mul_assoc _ _ J,
    ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]

private theorem form_trace_smooth (hw : IsKahler w) (ha : IsReal11 a) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ ((metricMatrix w e y)⁻¹ * formMatrix a e y).trace.re) z := by
  have h : ContDiffAt ℝ ∞ (fun y ↦ ((metricMatrix w e y)⁻¹ * formMatrix a e y).trace) z := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (metricMatrix_inv_smooth hw e hz i j).mul (ha.entry_smooth e hz j i)
  exact Complex.reCLM.contDiff.contDiffAt.comp z h

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Real part of the relative matrix trace in the distinguished chart. -/
@[expose] noncomputable def preferredTrace (w : ↥(closedForms n X)) (a : RawForm n X) (x : X) : ℝ :=
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  ((metricMatrix w e (e.val x))⁻¹ * formMatrix a e (e.val x)).trace.re

private theorem preferredTrace_eq (hw : IsKahler w) (ha : IsReal11 a) (e : Chart n X)
    {x : X} (hx : x ∈ e.val.source) :
    preferredTrace w a x = ((metricMatrix w e (e.val x))⁻¹ * formMatrix a e (e.val x)).trace.re := by
  let f : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  have hf : x ∈ f.val.source := mem_chart_source _ _
  have h := form_trace_change hw ha f e (f.val.map_source hf)
    (show f.val.symm (f.val x) ∈ e.val.source by rwa [f.val.left_inv hf])
  rw [f.val.left_inv hf] at h
  exact congrArg Complex.re h

/-- The global smooth real trace of a real (1,1) form in §2.3, with no hypothesis
on its exterior derivative. -/
@[expose] noncomputable def realFormTrace (hw : IsKahler w) (ha : IsReal11 a) : FunR where
  val := preferredTrace w a
  property := by
    let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
    intro x
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_iff_contDiffAt.mpr (form_trace_smooth hw ha e (e.val.map_source hx))
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
    exact (e.val.open_source.eventually_mem hx).mono fun _ hy ↦ preferredTrace_eq hw ha e hy

/-- Trace as a complex contraction, independent of chart, with real value. -/
theorem realFormTrace_apply (hw : IsKahler w) (ha : IsReal11 a) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (realFormTrace hw ha (e.val.symm z) : ℂ) =
      ((metricMatrix w e z)⁻¹ * formMatrix a e z).trace := by
  have h := preferredTrace_eq hw ha e (e.val.map_target hz)
  rw [e.val.right_inv hz] at h
  exact (congrArg Complex.ofReal h).trans (form_trace_real hw ha e hz)

/-- The printed contraction gⁱʲ̅ αᵢⱼ̅. The form has holomorphic index first,
whereas the stored matrix has the conjugated index first. -/
theorem realFormTrace_coordinates (hw : IsKahler w) (ha : IsReal11 a) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (realFormTrace hw ha (e.val.symm z) : ℂ) =
      ∑ i, ∑ j, (metricMatrix w e z)⁻¹ i j * (formMatrix a e z)ᵀ i j := by
  rw [realFormTrace_apply hw ha e hz]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]

/-- The trace restricted to closed real (1,1) forms, as a real linear map
to global smooth functions. -/
@[expose] noncomputable def metricTrace (hw : IsKahler w) :
    ↥(closedForms n X) →ₗ[ℝ] FunR where
  toFun b := realFormTrace hw (closedForm_isReal11 b)
  map_add' a b := by
    refine ContMDiffMap.ext fun x ↦ ?_
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
    change ((metricMatrix w e (e.val x))⁻¹ * metricMatrix (a + b) e (e.val x)).trace.re =
      ((metricMatrix w e (e.val x))⁻¹ * metricMatrix a e (e.val x)).trace.re +
      ((metricMatrix w e (e.val x))⁻¹ * metricMatrix b e (e.val x)).trace.re
    rw [metricMatrix_add, Matrix.mul_add, trace_add, Complex.add_re]
  map_smul' c a := by
    refine ContMDiffMap.ext fun x ↦ ?_
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
    change ((metricMatrix w e (e.val x))⁻¹ * metricMatrix (c • a) e (e.val x)).trace.re =
      c • ((metricMatrix w e (e.val x))⁻¹ * metricMatrix a e (e.val x)).trace.re
    rw [metricMatrix_smul, Matrix.mul_smul, trace_smul, Complex.smul_re]

theorem metricTrace_apply (hw : IsKahler w) (b : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (metricTrace hw b (e.val.symm z) : ℂ) =
      ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace :=
  realFormTrace_apply hw (closedForm_isReal11 b) e hz

theorem metricTrace_self (hw : IsKahler w) (x : X) : metricTrace hw w x = (n : ℝ) := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := metricTrace_apply hw w e (e.val.map_source hx)
  rw [e.val.left_inv hx, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e (e.val.map_source hx)).det_pos.ne'),
    trace_one, Fintype.card_fin] at h
  exact Complex.ofReal_injective (h.trans (Complex.ofReal_natCast n).symm)

/-- The complex Laplacian in the convention of §2.3, without a factor
of two or four between the complex Hessian and its trace. -/
@[expose] noncomputable def complexLaplacian (hw : IsKahler w) : FunR →ₗ[ℝ] FunR :=
  (metricTrace hw).comp (ddC n X)

theorem complexLaplacian_eq_trace (hw : IsKahler w) (φ : FunR) :
    complexLaplacian hw φ = metricTrace hw (ddC n X φ) := rfl

/-- The equation Δφ = gⁱʲ̅ ∂ᵢ∂ⱼ̅ φ, evaluated in an arbitrary holomorphic chart. -/
theorem complexLaplacian_apply (hw : IsKahler w) (φ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (complexLaplacian hw φ (e.val.symm z) : ℂ) =
      ((metricMatrix w e z)⁻¹ * leviMatrix (fderiv ℝ (fderiv ℝ (φ ∘ e.val.symm)) z)).trace := by
  rw [complexLaplacian_eq_trace, metricTrace_apply hw _ e hz, metricMatrix_ddC φ e hz]

theorem complexLaplacian_coordinates (hw : IsKahler w) (φ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (complexLaplacian hw φ (e.val.symm z) : ℂ) =
      ∑ i, ∑ j, (metricMatrix w e z)⁻¹ i j *
        leviMatrix (fderiv ℝ (fderiv ℝ (φ ∘ e.val.symm)) z) j i := by
  rw [complexLaplacian_apply hw φ e hz]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- At a local maximum the complex Hessian is negative semidefinite
and its global complex Laplacian is nonpositive. -/
theorem complexLaplacian_maximum (hw : IsKahler w) (φ : FunR) {x : X}
    (hx : IsLocalMax φ x) :
    (∀ e : Chart n X, x ∈ e.val.source → metricMatrix (ddC n X φ) e (e.val x) ≤ 0) ∧
      complexLaplacian hw φ x ≤ 0 := by
  let f : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  have hf : x ∈ f.val.source := mem_chart_source _ _
  have hm := smooth_maximum φ.contMDiff hx
  have hneg : metricMatrix (ddC n X φ) f (f.val x) ≤ 0 := by
    rw [metricMatrix_ddC φ f (f.val.map_source hf)]
    exact hm.1
  constructor
  · intro e he
    have hfe : e.val.symm (e.val x) ∈ f.val.source := by rwa [e.val.left_inv he]
    rw [metricMatrix_change _ e f (e.val.map_source he) hfe, e.val.left_inv he]
    apply neg_nonneg.mp
    rw [← Matrix.neg_mul, ← Matrix.mul_neg]
    exact ((Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hneg)).conjTranspose_mul_mul_same _).nonneg
  have h := complexLaplacian_apply hw φ f (f.val.map_source hf)
  rw [f.val.left_inv hf] at h
  have hle := hm.2.2 _ (metricMatrix_posDef hw f (f.val.map_source hf))
  rw [← h] at hle
  exact (Complex.nonpos_iff.mp hle).1

theorem complexLaplacian_minimum (hw : IsKahler w) (φ : FunR) {x : X}
    (hx : IsLocalMin φ x) : 0 ≤ complexLaplacian hw φ x := by
  have h := (complexLaplacian_maximum hw (-φ) (x := x) hx.neg).2
  rw [map_neg] at h
  exact neg_nonpos.mp h

end KAWA
