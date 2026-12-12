module

public import LeanWorkspace.KAWA.FlowJets
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # The signed top-power density along a line of real closed (1,1)-forms -/

public section
namespace KAWA
open Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- Signed ratio aⁿ/wⁿ. Only the denominator must be positive. -/
@[expose] noncomputable def relativeDet (_hw : IsKahler w) (a : ↥(closedForms n X)) (x : X) : ℝ :=
  (metricMatrix a (achart V x) (chartAt V x x)).det.re /
    (metricMatrix w (achart V x) (chartAt V x x)).det.re

theorem relativeDet_chart (hw : IsKahler w) (a : ↥(closedForms n X))
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    relativeDet hw a x = (metricMatrix a e (e.val x)).det.re /
      (metricMatrix w e (e.val x)).det.re := by
  let f := achart V x
  have hy : x ∈ f.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hy' : e.val.symm (e.val x) ∈ f.val.source := by rwa [e.val.left_inv hx]
  have h := (metricMatrix_det_pos hw e hz).ne'
  rw [metricMatrix_det_change hw e f hz hy'] at h ⊢
  rw [metricMatrix_det_change_complex a e f hz hy', Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_div_mul_left _ _ (left_ne_zero_of_mul h), e.val.left_inv hx]
  rfl

theorem continuous_relativeDet (hw : IsKahler w) (a : ↥(closedForms n X)) :
    Continuous (relativeDet hw a) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have ha : ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix a e y).det.re) (e.val x) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (metricMatrix_det_contDiffAt a e hz)
  have hc := (ha.continuousAt.div (metricMatrix_det_smooth hw e hz).continuousAt
    (metricMatrix_det_pos hw e hz).ne').comp (e.val.continuousAt hx)
  exact hc.congr ((e.val.open_source.eventually_mem hx).mono fun _ hy ↦
    (relativeDet_chart hw a e hy).symm)

/-- Jacobi's formula for the ratio, at any positive member of the family. -/
theorem relativeDet_variation (hw : IsKahler w) {t : ℝ} (hp : IsKahler (b + t • a)) (x : X) :
    HasDerivAt (fun r : ℝ ↦ relativeDet hw (b + r • a) x)
      (relativeDet hw (b + t • a) x * metricTrace hp a x) t := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let A := metricMatrix b e (e.val x)
  let B := metricMatrix a e (e.val x)
  have hd : HasDerivAt (fun r : ℝ ↦ A + r • B) B t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const B).const_add A
  have hi : IsUnit (A + t • B).det := by
    have h := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hp e hz).det_pos.ne'
    rwa [metricMatrix_add, metricMatrix_smul] at h
  have he := (hasDerivWithinAt_det (hd.hasDerivWithinAt (s := univ)) hi).hasDerivAt univ_mem
  have htrace : (metricTrace hp a x : ℂ) = ((A + t • B)⁻¹ * B).trace := by
    have h := metricTrace_apply hp a e hz
    rwa [e.val.left_inv hx, metricMatrix_add, metricMatrix_smul] at h
  have hdet : ((A + t • B).det.re : ℂ) = (A + t • B).det := by
    have h := metricMatrix_det_real hp e hz
    rwa [metricMatrix_add, metricMatrix_smul] at h
  rw [← htrace, ← hdet, ← Complex.ofReal_mul] at he
  have hr : HasDerivAt (fun r : ℝ ↦ (A + r • B).det.re)
      ((A + t • B).det.re * metricTrace hp a x) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t he
  simp only [relativeDet, metricMatrix_add, metricMatrix_smul, div_mul_eq_mul_div]
  exact hr.div_const _

open Polynomial in
/-- The polynomial is obtained by expanding the determinant over ℂ[X] and
taking the real part of each coefficient. Singular members are allowed. -/
theorem relativeDet_polynomial (hw : IsKahler w) (b a : ↥(closedForms n X)) (x : X) :
    ∃ p : Polynomial ℝ, p.degree < ↑(n + 1) ∧
      ∀ t : ℝ, p.eval t = relativeDet hw (b + t • a) x := by
  let e := achart V x
  let A := metricMatrix b e (e.val x)
  let B := metricMatrix a e (e.val x)
  let d := (metricMatrix w e (e.val x)).det.re
  let p := ((Polynomial.X : Polynomial ℂ) • B.map C + A.map C).det
  have hp : p.natDegree < n + 1 :=
    Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using natDegree_det_X_add_C_le B A)
  have he (t : ℝ) : p.eval (t : ℂ) = (A + t • B).det := by
    change evalRingHom (t : ℂ) (((Polynomial.X : Polynomial ℂ) • B.map C + A.map C).det) = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.real_smul, add_comm]
    exact mul_comm _ _
  refine ⟨∑ i ∈ Finset.range (n + 1), C ((p.coeff i).re / d) * Polynomial.X ^ i, ?_, ?_⟩
  · apply (degree_lt_iff_coeff_zero _ (n+1)).mpr
    intro m hm
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right ((Finset.mem_range.mp hi).trans_le hm).ne']
  intro t
  simp only [relativeDet, metricMatrix_add, metricMatrix_smul]
  change _ = (A + t • B).det.re / d
  rw [← he, eval_eq_sum_range' hp, Complex.re_sum, Finset.sum_div, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_mul_eq_mul_div]

end KAWA
