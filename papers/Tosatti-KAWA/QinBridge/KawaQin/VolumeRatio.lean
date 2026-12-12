module

public import KawaQin.Stokes
public import LeanWorkspace.KAWA.KahlerVolume
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-!
# Change of measure for Kähler metrics and positive volumes

The factor from the real model basis cancels in the quotient of Gram densities.
The convention for a top power is ω^n, so its coefficient contains n! even though
the quotient between two such top powers is the quotient of metric determinants.
-/

public section
namespace KAWA

open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff ENNReal ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The density of the metric induced by b relative to that of w, at any point
in the preferred chart of p. -/
theorem realMetric_volumeDensity_of_mem (hw : IsKahler w) (hb : IsKahler b)
    (p : X) {x : X} (hx : x ∈ (chartAt V p).source) :
    riemannianVolumeDensity (realMetric hw) (realMetric hb) x =
      (metricMatrix b (achart V p) (chartAt V p x)).det.re /
      (metricMatrix w (achart V p) (chartAt V p x)).det.re := by
  let d := (chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv
  have hz := (chartAt V p).map_source hx
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ p hx,
    chartDensity, chartDensity, realMetric_chartGram hb p hx, realMetric_chartGram hw p hx,
    realGram_density d (metricMatrix_posDef hb (achart V p) hz),
    realGram_density d (metricMatrix_posDef hw (achart V p) hz),
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr (realGram_posDef d Matrix.PosDef.one).det_pos).ne']

theorem realMetric_volumeDensity (hw : IsKahler w) (hb : IsKahler b) (x : X) :
    riemannianVolumeDensity (realMetric hw) (realMetric hb) x =
      (metricMatrix b (achart V x) (chartAt V x x)).det.re /
      (metricMatrix w (achart V x) (chartAt V x x)).det.re :=
  realMetric_volumeDensity_of_mem hw hb x (mem_chart_source V x)

theorem realMetric_volumeDensity_exp (hw : IsKahler w) (hb : IsKahler b) (x : X) :
    riemannianVolumeDensity (realMetric hw) (realMetric hb) x =
      Real.exp (volumeLogRatio (kahlerVolume b hb) (kahlerVolume w hw) x) := by
  have hx : x ∈ (achart V x).val.source := mem_chart_source V x
  have hz := (achart V x).val.map_source hx
  have h := kahlerVolume_log_ratio hb hw (achart V x) hz
  rw [(achart V x).val.left_inv hx] at h
  rw [realMetric_volumeDensity hw hb, h,
    Real.exp_log (div_pos (metricMatrix_det_pos hb _ hz) (metricMatrix_det_pos hw _ hz))]
  rfl

/-- Change of measure in an arbitrary holomorphic chart from the atlas. -/
theorem realMetric_volumeDensity_chart (hw : IsKahler w) (hb : IsKahler b)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    riemannianVolumeDensity (realMetric hw) (realMetric hb) (e.val.symm z) =
      (metricMatrix b e z).det.re / (metricMatrix w e z).det.re := by
  rw [realMetric_volumeDensity_exp, kahlerVolume_log_ratio hb hw e hz,
    Real.exp_log (div_pos (metricMatrix_det_pos hb e hz) (metricMatrix_det_pos hw e hz))]

theorem realMetric_volumeMeasure_eq_withDensity (hw : IsKahler w) (hb : IsKahler b) :
    riemannianVolumeMeasure (I := J) (M := X) (realMetric hb) =
      (riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)).withDensity
        (fun x ↦ ENNReal.ofReal ((metricMatrix b (achart V x) (chartAt V x x)).det.re /
          (metricMatrix w (achart V x) (chartAt V x x)).det.re)) := by
  rw [riemannianVolumeMeasure_eq_withDensity (realMetric hw) (realMetric hb)]
  simp_rw [realMetric_volumeDensity hw hb]

/-- No integrability hypothesis is needed for the totalized Bochner integral. -/
theorem integral_realMetric_eq_integral_det_ratio (hw : IsKahler w) (hb : IsKahler b)
    (f : X → ℝ) :
    (∫ x, f x ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetric hb))) =
      ∫ x, (metricMatrix b (achart V x) (chartAt V x x)).det.re /
        (metricMatrix w (achart V x) (chartAt V x x)).det.re * f x
          ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)) := by
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
    (realMetric hw) (realMetric hb)]
  simp_rw [realMetric_volumeDensity hw hb, smul_eq_mul]

theorem integral_realMetric_eq_integral_volumeRatio (hw : IsKahler w) (hb : IsKahler b)
    (f : X → ℝ) :
    (∫ x, f x ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetric hb))) =
      ∫ x, Real.exp (volumeLogRatio (kahlerVolume b hb) (kahlerVolume w hw) x) * f x
        ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)) := by
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
    (realMetric hw) (realMetric hb)]
  simp_rw [realMetric_volumeDensity_exp hw hb, smul_eq_mul]

omit [T2Space X] [CompactSpace X] in
theorem exp_volumeLogRatio_chart (Ω Θ : PositiveVolume n X) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    Real.exp (volumeLogRatio Ω Θ (e.val.symm z)) = Ω.density e z / Θ.density e z := by
  rw [volumeLogRatio_chart Ω Θ e hz,
    Real.exp_log (div_pos (Ω.positive e z hz) (Θ.positive e z hz))]

omit [T2Space X] [CompactSpace X] in
private theorem exp_volumeLogRatio_mul (Ω Θ Λ : PositiveVolume n X) (x : X) :
    Real.exp (volumeLogRatio Ω Θ x) * Real.exp (volumeLogRatio Θ Λ x) =
      Real.exp (volumeLogRatio Ω Λ x) := by
  rw [← Real.exp_add]
  change Real.exp (logDensityDiff Ω Θ x + logDensityDiff Θ Λ x) =
    Real.exp (logDensityDiff Ω Λ x)
  unfold logDensityDiff
  dsimp only
  rw [sub_add_sub_cancel]

omit [T2Space X] [CompactSpace X] in
private theorem measurable_volumeRatio (Ω Θ : PositiveVolume n X) :
    Measurable (fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio Ω Θ x))) :=
  ENNReal.measurable_ofReal.comp (volumeLogRatio Ω Θ).contMDiff.continuous.rexp.measurable

/-- The measure attached to a positive volume Ω via a reference Kähler metric.
It uses the top-power convention, with ω^n corresponding to n! times dVol_g.
The next lemmas show that the construction is independent of the reference. -/
@[expose] noncomputable def positiveVolumeMeasure (hw : IsKahler w) (Ω : PositiveVolume n X) :
    @MeasureTheory.Measure X (borel X) :=
  (riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)).withDensity
    (fun x ↦ ENNReal.ofReal ((n.factorial : ℝ) *
      Real.exp (volumeLogRatio Ω (kahlerVolume w hw) x)))

private theorem measurable_positiveVolumeDensity (hw : IsKahler w) (Ω : PositiveVolume n X) :
    Measurable (fun x ↦ ENNReal.ofReal ((n.factorial : ℝ) *
      Real.exp (volumeLogRatio Ω (kahlerVolume w hw) x))) :=
  ENNReal.measurable_ofReal.comp ((continuous_const (y := (n.factorial : ℝ))).mul
    (volumeLogRatio Ω (kahlerVolume w hw)).contMDiff.continuous.rexp).measurable

theorem positiveVolumeMeasure_independent (hw : IsKahler w) (hb : IsKahler b)
    (Ω : PositiveVolume n X) : positiveVolumeMeasure hb Ω = positiveVolumeMeasure hw Ω := by
  unfold positiveVolumeMeasure
  rw [riemannianVolumeMeasure_eq_withDensity (realMetric hw) (realMetric hb)]
  simp_rw [realMetric_volumeDensity_exp hw hb]
  rw [← withDensity_mul _ (measurable_volumeRatio _ _) (measurable_positiveVolumeDensity hb Ω)]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm, mul_assoc,
    exp_volumeLogRatio_mul]

theorem positiveVolumeMeasure_kahlerVolume (hw : IsKahler w) :
    positiveVolumeMeasure hw (kahlerVolume w hw) =
      (n.factorial : ℝ≥0∞) • riemannianVolumeMeasure (I := J) (M := X) (realMetric hw) := by
  have h (x : X) : volumeLogRatio (kahlerVolume w hw) (kahlerVolume w hw) x = 0 := by
    change logDensityDiff _ _ x = 0
    simp [logDensityDiff]
  unfold positiveVolumeMeasure
  simp_rw [h, Real.exp_zero, mul_one, ENNReal.ofReal_natCast]
  exact withDensity_const _

/-- The quotient of any two positive volume forms is their Radon–Nikodym density. -/
theorem positiveVolumeMeasure_eq_withDensity (hw : IsKahler w) (Ω Θ : PositiveVolume n X) :
    positiveVolumeMeasure hw Ω = (positiveVolumeMeasure hw Θ).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (volumeLogRatio Ω Θ x))) := by
  unfold positiveVolumeMeasure
  rw [← withDensity_mul _ (measurable_positiveVolumeDensity hw Θ) (measurable_volumeRatio Ω Θ)]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_pos (factorial_pos_real n) (Real.exp_pos _)).le,
    mul_assoc, mul_comm (Real.exp (volumeLogRatio Θ _ x)), exp_volumeLogRatio_mul]

theorem integral_positiveVolumeMeasure_eq_integral_volumeRatio (hw : IsKahler w)
    (Ω Θ : PositiveVolume n X) (f : X → ℝ) :
    (∫ x, f x ∂(positiveVolumeMeasure hw Ω)) =
      ∫ x, Real.exp (volumeLogRatio Ω Θ x) * f x ∂(positiveVolumeMeasure hw Θ) := by
  rw [positiveVolumeMeasure_eq_withDensity hw Ω Θ,
    integral_withDensity_eq_integral_toReal_smul (measurable_volumeRatio Ω Θ)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem positiveVolumeMeasure_isFiniteMeasure (hw : IsKahler w) (Ω : PositiveVolume n X) :
    IsFiniteMeasure (positiveVolumeMeasure hw Ω) := by
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have h : Continuous (fun x ↦ (n.factorial : ℝ) *
      Real.exp (volumeLogRatio Ω (kahlerVolume w hw) x)) :=
    continuous_const.mul (volumeLogRatio Ω (kahlerVolume w hw)).contMDiff.continuous.rexp
  apply isFiniteMeasure_withDensity
  apply (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (mul_pos (factorial_pos_real n) (Real.exp_pos _)).le)).mpr
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem positiveVolumeMeasure_isOpenPosMeasure (hw : IsKahler w) (Ω : PositiveVolume n X) :
    (positiveVolumeMeasure hw Ω).IsOpenPosMeasure := by
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have h : μ ≪ positiveVolumeMeasure hw Ω := by
    apply withDensity_absolutelyContinuous' (measurable_positiveVolumeDensity hw Ω).aemeasurable
    exact Filter.Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_pos.mpr (mul_pos (factorial_pos_real n) (Real.exp_pos _))).ne'
  exact h.isOpenPosMeasure

/-- Writing Ω relative to the metric volume multiplies the integrand by
n! Ω/ω^n. In particular, taking Ω = ω^n recovers the factor n!. -/
theorem integral_positiveVolumeMeasure_eq_integral_realMetric (hw : IsKahler w)
    (Ω : PositiveVolume n X) (f : X → ℝ) :
    (∫ x, f x ∂(positiveVolumeMeasure hw Ω)) =
      ∫ x, (n.factorial : ℝ) * Real.exp (volumeLogRatio Ω (kahlerVolume w hw) x) * f x
        ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetric hw)) := by
  rw [positiveVolumeMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_positiveVolumeDensity hw Ω)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f]
  simp_rw [ENNReal.toReal_ofReal (mul_pos (factorial_pos_real n) (Real.exp_pos _)).le,
    smul_eq_mul]

end KAWA
