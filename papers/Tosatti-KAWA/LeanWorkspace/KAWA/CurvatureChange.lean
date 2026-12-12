module

public import LeanWorkspace.KAWA.SingularitySet
import LeanWorkspace.KAWA.LoweredCurvature
import LeanWorkspace.KAWA.ChartJacobian
import Mathlib.Tactic.Ring

/-! # Holomorphic coordinate changes for the full curvature tensor -/

public section
namespace KAWA
open Matrix Complex Filter Set
open scoped Topology Manifold ContDiff Kronecker Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem basis_expansion (v : V) : ∑ k, v k • (Pi.single k 1 : V) = v := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).sum_repr v

private theorem clm_complex (L : V →L[ℝ] M) (c : ℂ) (v : V) :
    L (c • v) = (c.re : ℂ) • L v + (c.im : ℂ) • L (I • v) := by
  have he : c • v = c.re • v + c.im • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
  rw [he, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]

private theorem clm_complex_I (L : V →L[ℝ] M) (c : ℂ) (v : V) :
    L (I • c • v) = (c.re : ℂ) • L (I • v) - (c.im : ℂ) • L v := by
  rw [smul_comm, clm_complex, smul_smul I I, I_mul_I, neg_smul, one_smul, map_neg, smul_neg,
    sub_eq_add_neg]

private theorem wirtinger_linear (g : V → M) (z v : V) (c : ℂ) :
    wirtinger g z (c • v) = c • wirtinger g z v := by
  erw [wirtinger, wirtinger, clm_complex_I, clm_complex]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  conv_rhs => lhs; rw [← Complex.re_add_im c]
  ring_nf
  rw [Complex.I_sq]
  ring!

private theorem wirtingerBar_antilinear (g : V → M) (z v : V) (c : ℂ) :
    wirtingerBar g z (c • v) = star c • wirtingerBar g z v := by
  erw [wirtingerBar, wirtingerBar, clm_complex_I, clm_complex]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  conv_rhs => lhs; rw [← Complex.re_add_im (star c), Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring!

private theorem wirtinger_chain {g : V → M} {F : V → V} {z : V}
    (hg : DifferentiableAt ℝ g (F z)) (hf : DifferentiableAt ℂ F z) (v : V) :
    wirtinger (g ∘ F) z v = ∑ a, fderiv ℂ F z v a • wirtinger g (F z) (Pi.single a 1) := by
  have h : wirtinger (g ∘ F) z v = wirtinger g (F z) (fderiv ℂ F z v) := by
    erw [wirtinger, wirtinger, fderiv_comp z hg (hf.restrictScalars ℝ), hf.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • (fderiv ℝ g (F z) (fderiv ℂ F z v) -
      I • fderiv ℝ g (F z) (fderiv ℂ F z (I • v))) = _
    rw [map_smul]
    rfl
  rw [h]
  conv_lhs => arg 3; rw [← basis_expansion (fderiv ℂ F z v)]
  simp only [← wirtinger_linear]
  simp only [wirtinger, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]

private theorem wirtingerBar_chain {g : V → M} {F : V → V} {z : V}
    (hg : DifferentiableAt ℝ g (F z)) (hf : DifferentiableAt ℂ F z) (v : V) :
    wirtingerBar (g ∘ F) z v =
      ∑ a, star (fderiv ℂ F z v a) • wirtingerBar g (F z) (Pi.single a 1) := by
  have h : wirtingerBar (g ∘ F) z v = wirtingerBar g (F z) (fderiv ℂ F z v) := by
    erw [wirtingerBar, wirtingerBar, fderiv_comp z hg (hf.restrictScalars ℝ), hf.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • (fderiv ℝ g (F z) (fderiv ℂ F z v) +
      I • fderiv ℝ g (F z) (fderiv ℂ F z (I • v))) = _
    rw [map_smul]
    rfl
  rw [h]
  conv_lhs => arg 3; rw [← basis_expansion (fderiv ℂ F z v)]
  simp only [← wirtingerBar_antilinear]
  simp only [wirtingerBar, Finset.smul_sum, map_sum,
    ← Finset.sum_add_distrib]

private noncomputable def jac (F : V → V) (z : V) : M :=
  LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap

private theorem jac_smooth {F : V → V} {z : V} (hf : ContDiffAt ℂ ω F z) :
    ContDiffAt ℂ ω (jac F) z := by
  have hd := hf.fderiv_right (m := ω) (by simp)
  change ContDiffAt ℂ ω (fun y ↦ (jac F y : Fin n → Fin n → ℂ)) z
  exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

private theorem wirtinger_hol {G : V → M} {z : V} (h : DifferentiableAt ℂ G z) (v : V) :
    wirtinger G z v = fderiv ℂ G z v := by
  erw [wirtinger, h.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ • (fderiv ℂ G z v - I • fderiv ℂ G z (I • v)) = _
  rw [map_smul, smul_smul, I_mul_I, neg_smul, one_smul, sub_neg_eq_add,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

private theorem wirtingerBar_hol {G : V → M} {z : V} (h : DifferentiableAt ℂ G z) (v : V) :
    wirtingerBar G z v = 0 := by
  erw [wirtingerBar, h.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ • (fderiv ℂ G z v + I • fderiv ℂ G z (I • v)) = _
  rw [map_smul, smul_smul, I_mul_I, neg_smul, one_smul, add_neg_cancel, smul_zero]

private theorem wirtinger_adjoint_hol {G : V → M} {z : V} (h : DifferentiableAt ℂ G z) (v : V) :
    wirtinger (fun y ↦ (G y)ᴴ) z v = 0 := by
  let L : M →L[ℝ] M := (starL ℝ).toContinuousLinearMap
  have hl := (L.hasFDerivAt.comp z (h.restrictScalars ℝ).hasFDerivAt).fderiv
  change wirtinger (L ∘ G) z v = _
  erw [wirtinger, hl, h.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ • ((fderiv ℂ G z v)ᴴ - I • (fderiv ℂ G z (I • v))ᴴ) = _
  rw [map_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self, smul_zero]

private theorem wirtinger_mul {f g : V → M} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V) :
    wirtinger (fun y ↦ f y * g y) z v = wirtinger f z v * g z + f z * wirtinger g z v := by
  unfold wirtinger
  erw [fderiv_matrix_mul_apply hf hg v, fderiv_matrix_mul_apply hf hg (I • v)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub]
  exact add_sub_add_comm _ _ _ _

private theorem wirtingerBar_add {f g : V → M} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : V) :
    wirtingerBar (fun y ↦ f y + g y) z v = wirtingerBar f z v + wirtingerBar g z v := by
  unfold wirtingerBar
  erw [fderiv_fun_add hf hg]
  simp only [_root_.add_apply, smul_add]
  exact add_add_add_comm _ _ _ _

private theorem wirtingerBar_sum {g : Fin n → V → M} {z : V}
    (hg : ∀ i, DifferentiableAt ℝ (g i) z) (v : V) :
    wirtingerBar (fun y ↦ ∑ i, g i y) z v = ∑ i, wirtingerBar (g i) z v := by
  unfold wirtingerBar
  erw [fderiv_fun_sum (fun i _ ↦ hg i)]
  simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

private theorem wirtingerBar_smul {c : V → ℂ} {g : V → M} {z : V}
    (hc : DifferentiableAt ℂ c z) (hg : DifferentiableAt ℝ g z) (v : V) :
    wirtingerBar (fun y ↦ c y • g y) z v = c z • wirtingerBar g z v := by
  unfold wirtingerBar
  erw [fderiv_fun_smul (hc.restrictScalars ℝ) hg, hc.fderiv_restrictScalars ℝ]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  change (2 : ℂ)⁻¹ • (c z • _ + (fderiv ℂ c z v) • g z +
    I • (c z • _ + (fderiv ℂ c z (I • v)) • g z)) = _
  rw [map_smul (fderiv ℂ c z)]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring_nf
  rw [I_sq]
  ring!


private theorem pulled_derivative {K : V → M} {F : V → V} {z : V}
    (hf : ContDiffAt ℂ ω F z) (hk : DifferentiableAt ℝ K (F z)) (v : V) :
    wirtinger (fun y ↦ (jac F y)ᴴ * K (F y) * jac F y) z v =
      (jac F z)ᴴ * (∑ a, fderiv ℂ F z v a • wirtinger K (F z) (Pi.single a 1)) * jac F z +
      (jac F z)ᴴ * K (F z) * (fderiv ℂ (jac F) z v) := by
  have hf' := hf.differentiableAt (by simp)
  have hJ := (jac_smooth hf).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y ↦ (jac F y)ᴴ) z :=
    (starL ℝ).toContinuousLinearMap.differentiableAt.comp z (hJ.restrictScalars ℝ)
  have hg := hk.comp z (hf'.restrictScalars ℝ)
  erw [wirtinger_mul (differentiableAt_matrix_mul hs hg) (hJ.restrictScalars ℝ),
    wirtinger_mul hs hg, wirtinger_adjoint_hol hJ, Matrix.zero_mul, zero_add,
    wirtinger_hol hJ, wirtinger_chain hk hf']
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)}

private theorem metric_times_chern (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (k : Fin n) :
    metricMatrix w e z * chernSymbol w e z k =
      wirtinger (metricMatrix w e) z (Pi.single k 1) := by
  rw [chernSymbol, Matrix.mul_nonsing_inv_cancel_left _ _
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw e hz).det_pos.ne')]

/-- In the overlap formula, the derivative of the holomorphic frame
change is the only inhomogeneous term. -/
private theorem change_symbol (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) (k : Fin n) :
    let F := f.val ∘ e.val.symm
    let J := jac F
    J z * chernSymbol w e z k =
      (∑ a, J z a k • chernSymbol w f (F z) a) * J z + fderiv ℂ J z (Pi.single k 1) := by
  intro F J
  have hy : F z ∈ f.val.target := f.val.map_source hx
  have ht : ContDiffAt ℂ ω F z := chart_change_contDiffAt e f hz hx
  have hJ : IsUnit (J z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (chartJac_ne_zero e f hz hx))
  have hK := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hw f hy).det_pos.ne')
  have he : metricMatrix w e =ᶠ[𝓝 z] fun y ↦ (J y)ᴴ * metricMatrix w f (F y) * J y := by
    filter_upwards [e.val.open_target.eventually_mem hz, (e.val.continuousAt_symm hz).tendsto.eventually
      (f.val.open_source.eventually_mem hx)] with y hy hy'
    exact metricMatrix_change w e f hy hy'
  have hd : wirtinger (metricMatrix w e) z (Pi.single k 1) =
      (J z)ᴴ * (∑ a, J z a k • wirtinger (metricMatrix w f) (F z) (Pi.single a 1)) * J z +
      (J z)ᴴ * metricMatrix w f (F z) * (fderiv ℂ J z (Pi.single k 1)) := by
    rw [show wirtinger (metricMatrix w e) z (Pi.single k 1) =
        wirtinger (fun y ↦ (J y)ᴴ * metricMatrix w f (F y) * J y) z (Pi.single k 1) from by
          erw [wirtinger, wirtinger, he.fderiv_eq (𝕜 := ℝ)]
          rfl]
    exact pulled_derivative ht ((metricMatrix_smooth w f hy).differentiableAt (by simp)) _
  apply ((show IsUnit (J z)ᴴ from hJ.star).mul hK).mul_left_cancel
  rw [← Matrix.mul_assoc, ← he.eq_of_nhds, metric_times_chern hw e hz k, hd, Matrix.mul_add]
  congr 1
  rw [← Matrix.mul_assoc ((J z)ᴴ * metricMatrix w f (F z)),
    Matrix.mul_assoc (J z)ᴴ (metricMatrix w f (F z))]
  simp only [Matrix.mul_sum, Matrix.mul_smul, metric_times_chern hw f hy]

private theorem change_curvature (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) (k l : Fin n) :
    let F := f.val ∘ e.val.symm
    let J := jac F
    J z * chernCurvature w e z k l =
      (∑ a, ∑ b, J z a k • star (J z b l) • chernCurvature w f (F z) a b) * J z := by
  intro F J
  have hy : F z ∈ f.val.target := f.val.map_source hx
  have ht : ContDiffAt ℂ ω F z := chart_change_contDiffAt e f hz hx
  have hf := ht.differentiableAt (by simp)
  have hJ : ContDiffAt ℂ ω J z := jac_smooth ht
  have hd := hJ.differentiableAt (by simp)
  have hJ' : DifferentiableAt ℂ (fun y ↦ fderiv ℂ J y (Pi.single k 1)) z :=
    ((hJ.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt_one
  have hj (a : Fin n) : DifferentiableAt ℂ (fun y ↦ J y a k) z :=
    (Matrix.entryLinearMap ℂ ℂ a k).toContinuousLinearMap.differentiableAt.comp z hd
  let A := fun (a : Fin n) (y : V) ↦ J y a k • chernSymbol w f (F y) a
  have hΓ (a : Fin n) := (chernSymbol_differentiableAt hw f hy a).comp z (hf.restrictScalars ℝ)
  have hA (a : Fin n) : DifferentiableAt ℝ (A a) z :=
    ((hj a).restrictScalars ℝ).fun_smul (hΓ a)
  have hs : DifferentiableAt ℝ (fun y ↦ ∑ a, A a y) z :=
    DifferentiableAt.fun_sum (fun a _ ↦ hA a)
  have he : (fun y ↦ J y * chernSymbol w e y k) =ᶠ[𝓝 z]
      fun y ↦ (∑ a, A a y) * J y + fderiv ℂ J y (Pi.single k 1) := by
    filter_upwards [e.val.open_target.eventually_mem hz, (e.val.continuousAt_symm hz).tendsto.eventually
      (f.val.open_source.eventually_mem hx)] with y hy hy'
    exact change_symbol hw e f hy hy' k
  have h := wirtingerBar_congr he (Pi.single l 1)
  erw [wirtingerBar_matrix_mul (hd.restrictScalars ℝ) (chernSymbol_differentiableAt hw e hz k),
    wirtingerBar_add (differentiableAt_matrix_mul hs (hd.restrictScalars ℝ))
      (hJ'.restrictScalars ℝ),
    wirtingerBar_matrix_mul hs (hd.restrictScalars ℝ), wirtingerBar_sum hA,
    wirtingerBar_hol hd, wirtingerBar_hol hJ', Matrix.zero_mul, zero_add, Matrix.mul_zero,
    add_zero, add_zero] at h
  rw [chernCurvature, Matrix.mul_neg, h, ← Matrix.neg_mul, ← Finset.sum_neg_distrib]
  refine congrArg (· * J z) (Finset.sum_congr rfl fun a _ ↦ ?_)
  unfold A
  erw [wirtingerBar_smul (hj a) (hΓ a), wirtingerBar_chain (chernSymbol_differentiableAt hw f hy a) hf]
  simp only [chernCurvature, Finset.smul_sum, Finset.sum_neg_distrib, smul_neg]
  rfl

private theorem change_lowered (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) (k l : Fin n) :
    let F := f.val ∘ e.val.symm
    let J := jac F z
    loweredCurvature w e z k l =
      Jᴴ * (∑ a, ∑ b, J a k • star (J b l) • loweredCurvature w f (F z) a b) * J := by
  intro F J
  have hm : metricMatrix w e z = Jᴴ * metricMatrix w f (F z) * J :=
    metricMatrix_change w e f hz hx
  rw [loweredCurvature, hm, Matrix.mul_assoc, change_curvature hw e f hz hx k l]
  change (Jᴴ * metricMatrix w f (F z)) *
    ((∑ a, ∑ b, J a k • star (J b l) • chernCurvature w f (F z) a b) * J) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc Jᴴ]
  simp only [Matrix.mul_sum, Matrix.mul_smul, loweredCurvature]

/-- The complete transformation law, with the two holomorphic slots on
the right and the two conjugate slots on the left. -/
theorem curvatureComponents_change (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    let F := f.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    curvatureComponents w e z = (J ⊗ₖ J)ᴴ * curvatureComponents w f (F z) * (J ⊗ₖ J) := by
  intro F J
  apply Matrix.ext
  rintro ⟨j,l⟩ ⟨i,k⟩
  have h : loweredCurvature w e z k l =
      Jᴴ * (∑ a, ∑ b, J a k • star (J b l) • loweredCurvature w f (F z) a b) * J :=
    change_lowered hw e f hz hx k l
  simp only [curvatureComponents, Matrix.of_apply, h, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, star_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem curvatureNorm_change (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    curvatureNorm w e z = curvatureNorm w f (f.val (e.val.symm z)) :=
  curvatureNorm_eq_of_transform hw e f hz (f.val.map_source hx)
    (metricMatrix_change w e f hz hx) (curvatureComponents_change hw e f hz hx)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- Full curvature norm evaluated in the preferred chart. -/
@[expose] noncomputable def riemannNorm (w : ↥(closedForms n X)) (x : X) : ℝ :=
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ x⟩
  curvatureNorm w e (e.val x)

theorem riemannNorm_apply (hw : IsKahler w) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    riemannNorm w (e.val.symm z) = curvatureNorm w e z := by
  let f : Chart n X := ⟨chartAt V (e.val.symm z), chart_mem_atlas _ _⟩
  exact (curvatureNorm_change hw e f hz (mem_chart_source _ _)).symm

theorem singularitySet_eq_riemannNorm {w₀ : ↥(closedForms n X)}
    {v : ℝ → ↥(closedForms n X)} {T : ℝ} (hw : IsKahlerRicciFlow w₀ v T) :
    singularitySet v T = univ \ {x : X | ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ y ∈ U, riemannNorm (v t) y ≤ C} := by
  unfold singularitySet
  apply congrArg (univ \ ·)
  ext x
  constructor
  · rintro ⟨U,hx,ho,C,hC,h⟩
    refine ⟨U,hx,ho,C,hC,fun t ht y hy ↦ ?_⟩
    let e : Chart n X := ⟨chartAt V y, chart_mem_atlas _ _⟩
    have he : y ∈ e.val.source := mem_chart_source _ _
    exact h t ht e _ (e.val.map_source he) ((e.val.left_inv he).symm ▸ hy)
  · rintro ⟨U,hx,ho,C,hC,h⟩
    refine ⟨U,hx,ho,C,hC,fun t ht e z hz hy ↦ ?_⟩
    rw [← riemannNorm_apply (hw.2.2.choose t ht) e hz]
    exact h t ht _ hy

end KAWA
