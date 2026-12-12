module

public import KawaQin.FlowVolume
public import LeanWorkspace.KAWA.VolumeWedge

/-! # The first mixed intersection in the proof of Proposition 6.4 -/

public section
namespace KAWA
open Matrix MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => Fin n → ℂ

/-- The signed coordinate coefficient of a ∧ ω₀ⁿ⁻¹ divided by that of ω₀ⁿ. -/
@[expose] noncomputable def mixedRatio (hn : 0 < n) (h₀ : IsKahler w₀)
    (a : ↥(closedForms n X)) (x : X) : ℝ :=
  let e := achart V x
  let z := e.val x
  (topWedgeCoeff (fun i ↦ if i = ⟨0,hn⟩ then (formMatrix a.val e z)ᵀ
    else (metricMatrix w₀ e z)ᵀ)).re / (kahlerVolume w₀ h₀).density e z

theorem mixedRatio_eq_trace (hn : 0 < n) (h₀ : IsKahler w₀)
    (a : ↥(closedForms n X)) (x : X) :
    mixedRatio hn h₀ a x = metricTrace h₀ a x / (n : ℝ) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := wedgeTrace hn h₀ (closedForm_isReal11 a) e hz
  rw [e.val.left_inv hx, ← kahlerVolume_density_eq_topWedgeCoeff h₀ e hz] at h
  have he := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at he
  refine (div_eq_div_iff ((kahlerVolume w₀ h₀).positive e _ hz).ne'
    (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne').mpr ?_
  rw [mul_comm _ (n : ℝ)]
  exact he

/-- Integral in the interleaved holomorphic volume convention of §2. -/
@[expose] noncomputable def firstMixedIntegral (hn : 0 < n) (h₀ : IsKahler w₀)
    (a : ↥(closedForms n X)) : ℝ :=
  ∫ x, mixedRatio hn h₀ a x ∂(positiveVolumeMeasure h₀ (kahlerVolume w₀ h₀))

theorem firstMixedIntegral_eq (hn : 0 < n) (h₀ : IsKahler w₀) (a : ↥(closedForms n X)) :
    firstMixedIntegral hn h₀ a =
      (n.factorial : ℝ) * ((∫ x, metricTrace h₀ a x ∂(riemannianVolumeMeasure
        (realEuclideanModel n) X (realMetric h₀))) / (n : ℝ)) := by
  rw [firstMixedIntegral, integral_positiveVolumeMeasure_eq_integral_realMetric]
  have he (x : X) : Real.exp (volumeLogRatio (kahlerVolume w₀ h₀) (kahlerVolume w₀ h₀) x) = 1 := by
    rw [← realMetric_volumeDensity_exp, realMetric_volumeDensity]
    have hx : x ∈ (achart V x).val.source := mem_chart_source _ _
    exact div_self (metricMatrix_det_pos h₀ _ ((achart V x).val.map_source hx)).ne'
  simp_rw [he, mul_one, mixedRatio_eq_trace]
  rw [integral_const_mul, integral_div]

/-- Page 79, for every representative of c₁(K_X) and every positive dimension. -/
theorem IsKahlerRicciFlowOn.firstMixed_zero_of_bounded_volume
    (hw : IsKahlerRicciFlowOn w₀ w ⊤) (hn : 0 < n) (h₀ : IsKahler w₀)
    (ha : classOf n X a = -firstChernClass w₀ h₀)
    {C : ℝ} (hC : ∀ (s : ℝ) (hs : 0 ≤ s), kahlerMetricVolume
      (hw.kahler_at_time hs ENNReal.ofReal_lt_top) ≤ C) :
    firstMixedIntegral hn h₀ a = 0 := by
  have hs : classOf n X ((2 * Real.pi) • a) = -((2 * Real.pi) • firstChernClass w₀ h₀) := by
    rw [map_smul, ha, smul_neg]
  have h := hw.integral_slope_zero_of_bounded_volume h₀ hs hC
  rw [map_smul] at h
  change (∫ x, 2 * Real.pi * metricTrace h₀ a x ∂(riemannianVolumeMeasure
    (realEuclideanModel n) X (realMetric h₀))) = 0 at h
  rw [integral_const_mul] at h
  rw [firstMixedIntegral_eq, (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero two_ne_zero Real.pi_ne_zero), zero_div, mul_zero]

end KAWA
