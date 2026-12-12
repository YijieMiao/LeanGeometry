module

public import LeanWorkspace.KAWA.KahlerDual
public import LeanWorkspace.KAWA.MetricLogDerivative
public import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The density divergence of a symplectic contraction

Use the real trace of the derivative of a vector field, with no choice of
a complex-linear derivative. In complex coordinates the extra contribution
to the divergence is the directional derivative of the log determinant.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise Manifold ContDiff Topology ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem realTrace_coordinates (D : V →L[ℝ] V) :
    LinearMap.trace ℝ V D.toLinearMap =
      ∑ i, ((D (Pi.single i 1) i).re + (D (I • Pi.single i 1) i).im) := by
  let b := Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin n))
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_prod_type,
    Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [b, diag_apply, LinearMap.toMatrix_apply, Module.Basis.smulTower_apply,
    Module.Basis.smulTower_repr_mk, Pi.basisFun_repr, Pi.basisFun_apply,
    coe_basisOneI_repr, coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
  rfl

private noncomputable def complexPart (D : V →L[ℝ] V) (v : V) : V :=
  (2 : ℝ)⁻¹ • (D v - I • D (I • v))

private noncomputable def partMatrix (D : V →L[ℝ] V) : Mat :=
  Matrix.of fun i j ↦ complexPart D (Pi.single j 1) i

private theorem partMatrix_trace (D : V →L[ℝ] V) :
    (partMatrix D).trace + star (partMatrix D).trace =
      (LinearMap.trace ℝ V D.toLinearMap : ℂ) := by
  rw [Complex.star_def, Complex.add_conj, realTrace_coordinates, Complex.ofReal_inj,
    Matrix.trace, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, partMatrix, Matrix.of_apply, complexPart, Pi.smul_apply,
    Pi.sub_apply, Complex.smul_re, smul_eq_mul, Complex.sub_re, I_mul_re]
  ring

private theorem complexPart_I (D : V →L[ℝ] V) (v : V) :
    complexPart D (I • v) = I • complexPart D v := by
  simp only [complexPart, smul_smul I I, I_mul_I, neg_one_smul, map_neg, smul_neg,
    smul_comm I ((2 : ℝ)⁻¹), smul_sub, sub_neg_eq_add]
  rw [add_comm, smul_add]

private theorem pairing_part (A B : Mat) (D : V →L[ℝ] V)
    (h : ∀ u v : V, (star u ⬝ᵥ (B *ᵥ v)).im =
      (star (D u) ⬝ᵥ (A *ᵥ v)).im + (star u ⬝ᵥ (A *ᵥ D v)).im)
    (u v : V) :
    (star u ⬝ᵥ (B *ᵥ v)).im =
      (star (complexPart D u) ⬝ᵥ (A *ᵥ v)).im +
      (star u ⬝ᵥ (A *ᵥ complexPart D v)).im := by
  have hr := h (I • u) (I • v)
  simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, star_def,
    conj_I, smul_eq_mul, neg_mul, I_mul_im, neg_re, I_mul_re, neg_im] at hr
  simp only [complexPart, star_smul, star_sub, star_trivial, mulVec_smul, mulVec_sub,
    smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, Complex.smul_im,
    star_def, conj_I, smul_eq_mul, neg_mul, sub_im, neg_im, I_mul_im]
  linarith only [h u v, hr]

private theorem partMatrix_identity (A B : Mat) (D : V →L[ℝ] V)
    (h : ∀ u v : V, (star u ⬝ᵥ (B *ᵥ v)).im =
      (star (D u) ⬝ᵥ (A *ᵥ v)).im + (star u ⬝ᵥ (A *ᵥ D v)).im) :
    B = (partMatrix D)ᴴ * A + A * partMatrix D := by
  let P := partMatrix D
  have hp (i : Fin n) : P *ᵥ Pi.single i 1 = complexPart D (Pi.single i 1) := by
    rw [mulVec_single_one]
    rfl
  have he (u v : V) (hu : P *ᵥ u = complexPart D u)
      (hv : P *ᵥ v = complexPart D v) :
      (star u ⬝ᵥ (B *ᵥ v)).im = (star u ⬝ᵥ ((Pᴴ * A + A * P) *ᵥ v)).im := by
    rw [pairing_part A B D h, ← hu, ← hv, Matrix.star_mulVec,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, Matrix.dotProduct_mulVec (star u) Pᴴ, add_im]
  apply Matrix.ext
  intro i j
  have hi := he _ _ (hp i) (hp j)
  have hr := he _ (I • Pi.single j 1) (hp i) (by rw [mulVec_smul, hp, complexPart_I])
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im, Pi.star_single,
    star_one, single_dotProduct, one_mul, mulVec_single_one, Matrix.col] at hi hr
  exact Complex.ext hr hi

/-- The relative trace of the term obtained by differentiating both
arguments of the two-form is the real trace of the derivative. -/
theorem realTrace_of_metric_pairing {A B : Mat} (hA : A.PosDef) (D : V →L[ℝ] V)
    (h : ∀ u v : V, (star u ⬝ᵥ (B *ᵥ v)).im =
      (star (D u) ⬝ᵥ (A *ᵥ v)).im + (star u ⬝ᵥ (A *ᵥ D v)).im) :
    (A⁻¹ * B).trace = (LinearMap.trace ℝ V D.toLinearMap : ℂ) := by
  have hi := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [partMatrix_identity A B D h, Matrix.mul_add, trace_add, trace_mul_cycle',
    ← Matrix.mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A hi,
    one_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hi, one_mul, trace_conjTranspose,
    add_comm, partMatrix_trace]


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {w a : ↥(closedForms n X)}

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem metric_derivative_eval (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (d u v : V) :
    fderiv ℝ (w.val e) z d ![u,v] =
      2 * (star u ⬝ᵥ (fderiv ℝ (metricMatrix w e) z d *ᵥ v)).im := by
  let L : Mat →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ 2 * (star u ⬝ᵥ (A *ᵥ v)).im
      map_add' := by
        intro A B
        rw [Matrix.add_mulVec, dotProduct_add, add_im, mul_add]
      map_smul' := by
        intro c A
        simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_im,
          RingHom.id_apply, smul_eq_mul]
        ring }
  let M := ContinuousAlternatingMap.apply ℝ V ℝ ![u,v]
  have h₁ := M.hasFDerivAt.comp z
    ((w.property.2.1 e z hz).1.differentiableAt (by simp)).hasFDerivAt
  have h₂ := L.toContinuousLinearMap.hasFDerivAt.comp z
    ((metricMatrix_smooth w e hz).differentiableAt (by simp)).hasFDerivAt
  have he : M ∘ w.val e =ᶠ[𝓝 z] L.toContinuousLinearMap ∘ metricMatrix w e := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    exact metricMatrix_eval w e hy u v
  exact congrArg (fun f : V →L[ℝ] ℝ ↦ f d) (h₁.unique (h₂.congr_of_eventuallyEq he))

/-- Local divergence in the density det(g). No holomorphicity of U is assumed. -/
theorem metricTrace_extDeriv_eq_divergence (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {U : V → V}
    (hU : DifferentiableAt ℝ U z)
    (hb : b.val e =ᶠ[𝓝 z] fun y ↦ (w.val e y).curryLeft (U y))
    (ha : a.val e z = extDeriv (b.val e) z) :
    metricTrace hw a (e.val.symm z) =
      LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap +
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) := by
  have h := realTrace_of_metric_pairing (B := metricMatrix a e z -
    fderiv ℝ (metricMatrix w e) z (U z)) (metricMatrix_posDef hw e hz) (fderiv ℝ U z)
  have he := h (by
    intro u v
    have hc := chart_cartan_identity w b e hz hU hb u v
    rw [← ha, metricMatrix_eval a e hz, metric_derivative_eval w e hz,
      metricMatrix_eval w e hz, metricMatrix_eval w e hz] at hc
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_im]
    linarith only [hc])
  rw [Matrix.mul_sub, trace_sub, ← metricTrace_apply hw a e hz,
    ← metricMatrix_log_det_fderiv hw e hz, sub_eq_iff_eq_add] at he
  exact Complex.ofReal_injective (he.trans (Complex.ofReal_add _ _).symm)

/-- Every primitive of an exact real (1,1)-form determines the required
local vector field canonically. The same primitive works on the whole atlas. -/
theorem exact_metricTrace_divergence (hw : IsKahler w) (ha : IsExactForm a) :
    ∃ b : ↥(smoothOneForms n X), ∀ e : Chart n X, ∀ z ∈ e.val.target,
      metricTrace hw a (e.val.symm z) =
        LinearMap.trace ℝ V (fderiv ℝ (kahlerDual hw b e) z).toLinearMap +
        fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (kahlerDual hw b e z) := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨b, fun e z hz ↦ metricTrace_extDeriv_eq_divergence hw b e hz
    ((kahlerDual_smooth hw b e hz).differentiableAt (by simp)) ?_ (hb e z hz)⟩
  filter_upwards [e.val.open_target.mem_nhds hz] with y hy
  exact (kahlerDual_contraction hw b e hy).symm

end KAWA
