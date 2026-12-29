module

public import MScalarRigidity
public import MRealize
public import YUnique

/-!
# The prescribed-volume equation on arbitrary compact connected Kähler curves

In complex dimension one the determinant ratio coincides with the trace.
This reduces the full prescribed-volume problem, for an arbitrary reference
and arbitrary smooth positive density, to the centered scalar Poisson equation.
-/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder MatrixOrder

set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms 1 X)}
local notation "V" => (Fin 1 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin 1 → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel 1) X (realMetric h)

private theorem curve_matrix (hp : IsKahler p) (a : ↥(closedForms 1 X)) (e : Chart 1 X)
    {z : V} (hz : z ∈ e.val.target) :
    metricMatrix a e z = metricTrace hp a (e.val.symm z) • metricMatrix p e z := by
  let r := metricTrace hp a (e.val.symm z)
  have hm : (metricMatrix p e z)⁻¹ * metricMatrix a e z =
      r • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    rw [show i = 0 from Subsingleton.elim _ _, show j = 0 from Subsingleton.elim _ _]
    simpa [Matrix.trace, Fin.sum_univ_one, Complex.real_smul, r] using
      (metricTrace_apply hp a e hz).symm
  have hh := congrArg (fun B ↦ metricMatrix p e z * B) hm
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hp e hz).det_pos.ne'), Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hh
  exact hh

/-- The determinant ratio is linear in the numerator on a curve. -/
theorem curve_relativeDet (hp : IsKahler p) (a : ↥(closedForms 1 X)) (x : X) :
    relativeDet hp a x = metricTrace hp a x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := (metricMatrix_det_pos hp e hz).ne'
  rw [relativeDet_chart hp a e hx, curve_matrix hp a e hz, e.val.left_inv hx]
  apply (div_eq_iff h).mpr
  simp only [Matrix.det_fin_one, Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem curve_kahler_of_trace (hp : IsKahler p) (a : ↥(closedForms 1 X))
    (ha : ∀ x, 0 < metricTrace hp a x) : IsKahler a := by
  intro e z hz v hv
  let r := metricTrace hp a (e.val.symm z)
  have hm : metricMatrix a e z = metricMatrix (r • p) e z := by
    rw [metricMatrix_smul]
    exact curve_matrix hp a e hz
  rw [metricMatrix_eval a e hz, hm, ← metricMatrix_eval (r • p) e hz]
  exact mul_pos (ha _) (hp e z hz v hv)

variable [ConnectedSpace X]

/-- Smooth complex Monge–Ampère existence with an arbitrary Kähler class,
a possibly different reference metric and an unnormalized positive density. -/
theorem curve_prescribed (hp : IsKahler p) (b : ↥(closedForms 1 X)) (hb : IsKahler b)
    (ρ : FunR) (hρ : ∀ x, 0 < ρ x) :
    ∃ (q : ↥(closedForms 1 X)) (k : ℝ), IsKahler q ∧ classOf 1 X q = classOf 1 X b ∧
      0 < k ∧ ∀ x, relativeDet hp q x = k * ρ x := by
  let k := (∫ x, metricTrace hp b x ∂μ(hp)) / ∫ x, ρ x ∂μ(hp)
  have hb' := mass_positive hp (metricTrace hp b).contMDiff.continuous (metricTrace_pos hp hb)
  have hρ' := mass_positive hp ρ.contMDiff.continuous hρ
  have hk : 0 < k := div_pos hb' hρ'
  have hmass : k * (∫ x, ρ x ∂μ(hp)) = ∫ x, metricTrace hp b x ∂μ(hp) :=
    div_mul_cancel₀ _ hρ'.ne'
  let f := k • ρ - metricTrace hp b
  have hf : (∫ x, f x ∂μ(hp)) = 0 := by
    have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      ρ.contMDiff.continuous
    have hj := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      (metricTrace hp b).contMDiff.continuous
    change (∫ x, k * ρ x - metricTrace hp b x ∂μ(hp)) = 0
    rw [integral_sub (hi.const_mul k) hj, integral_const_mul, hmass, sub_self]
  obtain ⟨g, c, h⟩ := exists_trace_ddC_add_const hp f
  have hc : c = 0 := by
    let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      (metricTrace hp (ddC 1 X g)).contMDiff.continuous
    have hv := mass_positive hp (f := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
    rw [integral_const, smul_eq_mul, mul_one] at hv
    rw [h] at hf
    change (∫ x, metricTrace hp (ddC 1 X g) x + c * 1 ∂μ(hp)) = 0 at hf
    simp_rw [mul_one] at hf
    rw [integral_add hi (integrable_const c), integral_metricTrace_exact hp (isExactForm_ddC g),
      zero_add, integral_const, smul_eq_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left hv.ne'
  rw [hc, zero_smul, add_zero] at h
  let q := b + ddC 1 X g
  have ht (x : X) : metricTrace hp q x = k * ρ x := by
    rw [show q = _ from rfl, map_add, ← h]
    change metricTrace hp b x + (k * ρ x - metricTrace hp b x) = _
    exact add_sub_cancel _ _
  exact ⟨q, k, curve_kahler_of_trace hp q (fun x ↦ (ht x).symm ▸ mul_pos hk (hρ x)),
    (class_eq_iff 1 X q b).mpr ⟨g, rfl⟩, hk, fun x ↦ (curve_relativeDet hp q x).trans (ht x)⟩

/-- The sharp ratio realization on curves needs no external solvability hypothesis. -/
theorem curve_ratio_realization (hp : IsKahler p) (ha : IsNef 1 X (classOf 1 X α))
    (hv : 0 < topPowerIntegral hp α) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin 1))
    let t := topPowerIntegral hp α / ((1 : ℝ) * M)
    0 < M ∧ 0 < t ∧ HasLocalRealization hp α t := by
  simpa only [Nat.cast_one] using ratio_realization hp ha hv (curve_prescribed hp)

end KAWA.Yau
