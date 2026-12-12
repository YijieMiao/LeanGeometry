module

public import LeanWorkspace.KAWA.PositiveForms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local matrices and log determinants in KAWA §§2.1–2.2

The first matrix index is antiholomorphic, as in `closedForms`. Recovering each
coefficient by evaluation of the real two-form makes its regularity transparent.
The printed matrix is the transpose, which has the same determinant.
-/

public section
namespace KAWA

open Matrix Complex
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- The coefficient matrix, with the conjugated direction indexing the rows.
Evaluation at the pair (u,iv) recovers the real part, and (u,v) the imaginary part. -/
@[expose] noncomputable def metricMatrix (w : ↥(closedForms n X)) (e : Chart n X)
    (z : V) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ((w.val e z ![Pi.single i 1, I • Pi.single j 1] / 2 : ℝ) : ℂ) +
    ((w.val e z ![Pi.single i 1, Pi.single j 1] / 2 : ℝ) : ℂ) * I

/-- The formula for recovering coefficients agrees with every presentation,
without any local choice of a matrix-valued function. -/
theorem metricMatrix_eq_of_eval (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ u v : V, w.val e z ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im) :
    metricMatrix w e z = A := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [metricMatrix, Matrix.of_apply, h, mulVec_smul, dotProduct_smul, smul_eq_mul,
    I_mul_im, Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact Complex.re_add_im _

/-- The matrix of a closed real (1,1) form is Hermitian at each point of the chart. -/
theorem metricMatrix_isHermitian (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) : (metricMatrix w e z).IsHermitian := by
  obtain ⟨A, hA, ha⟩ := (w.property.2.1 e z hz).2.2
  rw [metricMatrix_eq_of_eval w e ha]
  exact hA

/-- Evaluation of the real two-form on arbitrary real tangent vectors. -/
theorem metricMatrix_eval (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    w.val e z ![u,v] = 2 * (star u ⬝ᵥ (metricMatrix w e z *ᵥ v)).im := by
  obtain ⟨A, _, ha⟩ := (w.property.2.1 e z hz).2.2
  rw [metricMatrix_eq_of_eval w e ha, ha]

/-- With holomorphic rows as in the printed formula, the determinant is unchanged. -/
theorem metricMatrix_printed (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    let g := (metricMatrix w e z)ᵀ
    g.det = (metricMatrix w e z).det ∧
      ∀ u v : V, (w.val e z ![u,v] : ℂ) =
        I * (∑ i, ∑ j, g i j * (u i * star (v j) - v i * star (u j))) := by
  refine ⟨det_transpose _, fun u v ↦ ?_⟩
  rw [metricMatrix_eval w e hz, hermitian_wedge_eval (metricMatrix_isHermitian w e hz)]

/-- Smoothness of the entries follows from evaluation at fixed vectors. -/
theorem metricMatrix_entry_smooth (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ metricMatrix w e y i j) z := by
  have h (v : V) : ContDiffAt ℝ ∞
      (fun y ↦ ((w.val e y ![Pi.single i 1,v] / 2 : ℝ) : ℂ)) z := by
    have he : ContDiffAt ℝ ∞ (fun y ↦ w.val e y ![Pi.single i 1,v]) z :=
      (ContinuousAlternatingMap.apply ℝ V ℝ ![Pi.single i 1,v]).contDiff.contDiffAt.comp z
        (w.property.2.1 e z hz).1
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (he.div_const 2)
  exact (h (I • Pi.single j 1)).add ((h (Pi.single j 1)).mul contDiffAt_const)

/-- Smoothness on the open target, with no regularity demanded of the zero extension. -/
theorem metricMatrix_smooth (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ (metricMatrix w e) z := by
  change ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y : Fin n → Fin n → ℂ)) z
  exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ metricMatrix_entry_smooth w e hz i j

/-- Pullback by the complex derivative of the atlas transition. -/
theorem metricMatrix_change (w : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
    metricMatrix w e z = Jᴴ * metricMatrix w f (f.val (e.val.symm z)) * J := by
  intro J
  have hJ : ∀ v : V, J *ᵥ v = fderiv ℂ (f.val ∘ e.val.symm) z v :=
    LinearMap.toMatrix'_mulVec _
  refine metricMatrix_eq_of_eval w e fun u v ↦ ?_
  rw [w.property.2.2 e f z hz hx, metricMatrix_eval w f (f.val.map_source hx),
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ]

/-- Smoothness of the determinant holds even for possibly degenerate forms. -/
theorem metricMatrix_det_contDiffAt (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y).det) z := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_prod fun i _ ↦ metricMatrix_entry_smooth w e hz (σ i) i)

/-- The determinant is a density of weight equal to the squared Jacobian norm. -/
theorem metricMatrix_det_change_complex (w : ↥(closedForms n X)) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
    (metricMatrix w e z).det =
      (Complex.normSq J.det : ℂ) * (metricMatrix w f (f.val (e.val.symm z))).det := by
  intro J
  rw [metricMatrix_change w e f hz hx, det_mul, det_mul, det_conjTranspose,
    Complex.star_def, Complex.normSq_eq_conj_mul_self]
  exact mul_right_comm _ _ _

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}

/-- The local matrix of a Kähler metric is positive definite. -/
theorem metricMatrix_posDef (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) : (metricMatrix w e z).PosDef :=
  (positive_iff_posDef (metricMatrix_isHermitian w e hz) (metricMatrix_eval w e hz)).mp (hw e z hz)

/-- The local determinant is a positive real number. -/
theorem metricMatrix_det_pos (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) : 0 < (metricMatrix w e z).det.re :=
  (Complex.pos_iff.mp (metricMatrix_posDef hw e hz).det_pos).1

/-- Taking the real part in the next formulas loses no information. -/
theorem metricMatrix_det_real (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ((metricMatrix w e z).det.re : ℂ) = (metricMatrix w e z).det :=
  Complex.ext (Complex.ofReal_re _) (Complex.pos_iff.mp (metricMatrix_posDef hw e hz).det_pos).2

/-- The positive real determinant is smooth in the chart. -/
theorem metricMatrix_det_smooth (_hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y).det.re) z :=
  Complex.reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)

/-- The positive density transforms by the squared modulus of the complex Jacobian. -/
theorem metricMatrix_det_change (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    (metricMatrix w e z).det.re =
      Complex.normSq (LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap).det *
        (metricMatrix w f (f.val (e.val.symm z))).det.re := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, metricMatrix_det_real hw e hz,
    metricMatrix_det_real hw f (f.val.map_source hx)]
  exact metricMatrix_det_change_complex w e f hz hx

/-- The local logarithm used for the Ricci form is real smooth. -/
theorem metricMatrix_log_det_smooth (hw : IsKahler w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ Real.log (metricMatrix w e y).det.re) z :=
  (metricMatrix_det_smooth hw e hz).log (metricMatrix_det_pos hw e hz).ne'

/-- The additive correction in the logarithmic transformation law is independent
of the metric. Both factors are nonzero, as follows from positivity in both charts. -/
theorem metricMatrix_log_det_change (hw : IsKahler w) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    Real.log (metricMatrix w e z).det.re =
      Real.log (Complex.normSq (LinearMap.toMatrix'
        (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap).det) +
        Real.log (metricMatrix w f (f.val (e.val.symm z))).det.re := by
  have h := (metricMatrix_det_pos hw e hz).ne'
  rw [metricMatrix_det_change hw e f hz hx] at h ⊢
  exact Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

/-- The logarithm of the ratio in §2.2 is independent of the chart. -/
theorem metricMatrix_log_ratio_change {b : ↥(closedForms n X)}
    (hw : IsKahler w) (hb : IsKahler b) (e f : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    Real.log ((metricMatrix b e z).det.re / (metricMatrix w e z).det.re) =
      Real.log ((metricMatrix b f (f.val (e.val.symm z))).det.re /
        (metricMatrix w f (f.val (e.val.symm z))).det.re) := by
  rw [Real.log_div (metricMatrix_det_pos hb e hz).ne' (metricMatrix_det_pos hw e hz).ne',
    Real.log_div (metricMatrix_det_pos hb f (f.val.map_source hx)).ne'
      (metricMatrix_det_pos hw f (f.val.map_source hx)).ne',
    metricMatrix_log_det_change hb e f hz hx, metricMatrix_log_det_change hw e f hz hx,
    add_sub_add_left_eq_sub]

end KAWA
