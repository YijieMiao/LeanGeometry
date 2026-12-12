module

public import KawaQin.VolumeRatio
public import LeanWorkspace.KAWA.RelativeDet
public import LeanWorkspace.KAWA.PolynomialIntegral
public import LeanWorkspace.KAWA.KahlerClass

/-!
# Top powers on X and invariance under exact perturbations

The normalization is ∫ aⁿ. The real metric volume uses the factor 1/n!.
-/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b a : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

/-- Signed integral of the top power. In a holomorphic chart the integrand is
n! times the metric determinant ratio with respect to real Riemannian volume. -/
@[expose] noncomputable def topPowerIntegral (hw : IsKahler w) (b : ↥(closedForms n X)) : ℝ :=
  (n.factorial : ℝ) * ∫ x, relativeDet hw b x ∂μ(hw)

theorem topPowerIntegral_independent (hw : IsKahler w) (hb : IsKahler b)
    (a : ↥(closedForms n X)) : topPowerIntegral hw a = topPowerIntegral hb a := by
  unfold topPowerIntegral
  rw [integral_realMetric_eq_integral_det_ratio hw hb]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hx : x ∈ (achart (Fin n → ℂ) x).val.source := mem_chart_source _ _
  have hz := (achart (Fin n → ℂ) x).val.map_source hx
  have hp : (metricMatrix b (achart (Fin n → ℂ) x) (chartAt (Fin n → ℂ) x x)).det.re ≠ 0 :=
    (metricMatrix_det_pos hb _ hz).ne'
  simp only [relativeDet]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hp]

theorem topPowerIntegral_eq_volume (hw : IsKahler w) (hb : IsKahler b) :
    topPowerIntegral hw b = (n.factorial : ℝ) * ∫ _ : X, (1 : ℝ) ∂μ(hb) := by
  rw [integral_realMetric_eq_integral_det_ratio hw hb]
  simp only [mul_one, topPowerIntegral, relativeDet]

theorem integral_kahlerVolume_one (hw : IsKahler w) (hb : IsKahler b) :
    (∫ _ : X, (1 : ℝ) ∂(positiveVolumeMeasure hw (kahlerVolume b hb))) =
      topPowerIntegral hw b := by
  rw [integral_positiveVolumeMeasure_eq_integral_realMetric, topPowerIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_one]
  rw [← realMetric_volumeDensity_exp hw hb, realMetric_volumeDensity hw hb]
  rfl

/-- The derivative formula requires positivity only at the instant of evaluation. -/
theorem topPowerIntegral_variation (hw : IsKahler w) (b a : ↥(closedForms n X)) :
    ∃ p : Polynomial ℝ, p.degree < ↑(n + 1) ∧
      (∀ t : ℝ, p.eval t = topPowerIntegral hw (b + t • a)) ∧
      ∀ (t : ℝ) (hp : IsKahler (b + t • a)), p.derivative.eval t =
        (n.factorial : ℝ) * ∫ x, metricTrace hp a x ∂μ(hp) := by
  let : IsFiniteMeasure μ(hw) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let F := fun (t : ℝ) x ↦ relativeDet hw (b + t • a) x
  have hi (t : ℝ) : Integrable (F t) μ(hw) :=
    (continuous_relativeDet hw _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨p, hdeg, he, hd⟩ := integral_polynomial_family (relativeDet_polynomial hw b a) hi
  refine ⟨Polynomial.C (n.factorial : ℝ) * p, ?_, ?_, ?_⟩
  · rwa [Polynomial.degree_C_mul (factorial_pos_real n).ne']
  · intro t
    rw [Polynomial.eval_C_mul, he]
    rfl
  · intro t hp
    rw [Polynomial.derivative_C_mul, Polynomial.eval_C_mul,
      hd t _ (relativeDet_variation hw hp), integral_realMetric_eq_integral_det_ratio hw hp]
    rfl

theorem topPowerIntegral_polynomial (hw : IsKahler w) (b a : ↥(closedForms n X)) :
    ∃ p : Polynomial ℝ, p.degree < ↑(n + 1) ∧
      ∀ t : ℝ, p.eval t = topPowerIntegral hw (b + t • a) := by
  obtain ⟨p, hd, he, _⟩ := topPowerIntegral_variation hw b a
  exact ⟨p, hd, he⟩

private theorem topPowerIntegral_add_exact_of_positive (hw : IsKahler w)
    (hb : IsKahler b) (ha : IsExactForm a) :
    topPowerIntegral hw (b + a) = topPowerIntegral hw b := by
  obtain ⟨p, _, he, hd⟩ := topPowerIntegral_variation hw b a
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), p.derivative.eval t = 0 := by
    filter_upwards [eventually_kahler_variation hb a] with t hp
    rw [hd t hp, integral_metricTrace_exact hp ha, mul_zero]
  simpa only [he, one_smul, zero_smul, add_zero] using polynomial_constant_of_local_derivative h 1

/-- Both representatives may be degenerate. Apply the polynomial identity
on a second line through a positive form to remove positivity of the base. -/
theorem topPowerIntegral_add_exact (hw : IsKahler w) (b : ↥(closedForms n X))
    (ha : IsExactForm a) : topPowerIntegral hw (b + a) = topPowerIntegral hw b := by
  obtain ⟨p, _, hp⟩ := topPowerIntegral_polynomial hw (w + a) (b - w)
  obtain ⟨q, _, hq⟩ := topPowerIntegral_polynomial hw w (b - w)
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℝ)
    filter_upwards [eventually_kahler_variation hw (b - w)] with t ht
    change p.eval t = q.eval t
    rw [hp, hq, add_right_comm]
    exact topPowerIntegral_add_exact_of_positive hw ht ha
  have h := congrArg (Polynomial.eval 1) he
  rwa [hp, hq, one_smul, add_right_comm, show w + (b - w) = b by abel] at h

theorem topPowerIntegral_eq_of_class_eq (hw : IsKahler w)
    (h : classOf n X b = classOf n X a) :
    topPowerIntegral hw b = topPowerIntegral hw a := by
  obtain ⟨φ, rfl⟩ := (class_eq_iff n X b a).mp h
  exact topPowerIntegral_add_exact hw a (isExactForm_ddC φ)

end KAWA
