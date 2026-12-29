module

public import YPath
public import YBalance

/-! # Control of oscillation by two integrals -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

omit [T2Space X] in
/-- Normalize by the maximum without changing the complex Hessian. -/
theorem normalize_max (u : FunR) [Nonempty X] :
    ∃ (v : FunR) (b : ℝ), (∀ x, v x = u x - b) ∧ ddC n X v = ddC n X u ∧
      (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0 := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.contMDiff.continuous.continuousOn
  let f : FunR := ⟨fun _ ↦ u x, contMDiff_const⟩
  have hz : ddC n X f = 0 :=
    ddC_zero_of_locally_constant f fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  exact ⟨u-f,u x,fun _ ↦ rfl,by rw [map_sub, hz, sub_zero],
    fun y ↦ sub_nonpos.mpr (hx (mem_univ y)),x,sub_self _⟩

private theorem exp_osc {A m b u : ℝ} (hA : 0 < A) (hm : m ≤ u) :
    (b - m) * Real.exp (-A * (u - m)) ≤ |u - b| + 1 / A := by
  have h1 : (b - u) * Real.exp (-A * (u - m)) ≤ |u - b| := by
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hA.le) (sub_nonneg.mpr hm))
    exact (mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self (b-u))
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) he)
  have h2 : (u - m) * Real.exp (-A * (u - m)) ≤ 1 / A := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hA, one_mul,
      mul_comm]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  linarith only [h1,h2]

/-- The mass of the exponential localizes near a minimum. The constant on the
right depends on the reference volume and three scalar bounds. -/
theorem osc_of_exp_mass (hp : IsKahler p) (v w : FunR) {A c L b m : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hmb : m ≤ b)
    (hm : ∀ x, m ≤ v x + b) (hw : ∀ x, w x = Real.exp (-A * (v x + b - m)))
    (hl : (∫ x, |v x| ∂μ(hp)) ≤ L) (hi : c ≤ ∫ x, w x ∂μ(hp)) :
    b - m ≤ (L + μ(hp).real univ * (1 / A)) / c := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hv := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    v.contMDiff.continuous.abs
  have hwi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    w.contMDiff.continuous
  have he : (∫ x, (b-m) * w x ∂μ(hp)) ≤ ∫ x, |v x| + 1 / A ∂μ(hp) := by
    refine integral_mono (hwi.const_mul _) (hv.add (integrable_const _)) fun x ↦ ?_
    change (b-m)*w x ≤ |v x| + 1/A
    rw [hw]
    simpa only [add_sub_cancel_right] using exp_osc (b := b) hA (hm x)
  rw [integral_const_mul, integral_add hv (integrable_const _), integral_const, smul_eq_mul] at he
  exact (le_div_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hmb)).trans
    (he.trans (add_le_add_left hl _)))

end KAWA.Yau
