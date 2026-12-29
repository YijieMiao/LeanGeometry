module

public import CTChartMeasure

/-!
# Signed integrals on measurable chart pieces

On a compact Kähler manifold, localize the volume identity by a measurable
indicator. Compactness is used on the ambient manifold only. The chart
piece may approach the boundary of the target and the density need not
have a uniform bound there.
-/

public section
noncomputable section
namespace KAWA.CT
open MeasureTheory DifferentialGeometry Metric Set Filter IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Topology Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
attribute [local instance] realEuclideanModel_manifold
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)
local notation "ν" => modelHaar («E» := E)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- A Borel set in the target has a Borel image under the inverse chart. -/
theorem measurableSet_chart_symm_image (a : X) {s : Set E}
    (hs : @MeasurableSet E (borel E) s) (ht : s ⊆ (extChartAt J a).target) :
    @MeasurableSet X (borel X) ((extChartAt J a).symm '' s) := by
  classical
  let e := extChartAt J a
  have ho : MeasurableSet e.source := (isOpen_extChartAt_source (I := J) a).measurableSet
  have hm : Measurable (e.source.piecewise e (fun _ ↦ 0)) :=
    (continuousOn_extChartAt a).measurable_piecewise continuousOn_const ho
  have he : e.symm '' s = e.source ∩ (e.source.piecewise e (fun _ ↦ 0)) ⁻¹' s := by
    rw [e.symm_image_eq_source_inter_preimage ht]
    ext x
    by_cases hx : x ∈ e.source
    · simp only [mem_inter_iff, mem_preimage, piecewise_eq_of_mem _ _ _ hx]
    · simp only [mem_inter_iff, hx, false_and]
  rw [he]
  exact ho.inter (hm hs)

/-- Extension of the compact chart integral formula to arbitrary Borel pieces. -/
theorem chart_lintegral_density_mul (hb : IsKahler b) (a : X) {s : Set E}
    (hs : @MeasurableSet E (borel E) s) (ht : s ⊆ (extChartAt J a).target)
    (G : X → ℝ≥0∞) (hG : @Measurable X _ (borel X) _ G) :
    (∫⁻ x in (extChartAt J a).symm '' s, G x ∂μ(hb)) =
      ∫⁻ z in s, ENNReal.ofReal (chartDensityOnE (realMetric hb) a z) *
        G ((extChartAt J a).symm z) ∂ν := by
  let e := extChartAt J a
  have hm := measurableSet_chart_symm_image a hs ht
  let H := (e.symm '' s).indicator G
  have hH : Measurable H := hG.indicator hm
  have hzero (x : X) (hx : x ∉ (chartAt V a).source) : H x = 0 := by
    apply indicator_of_notMem
    rintro ⟨z, hz, rfl⟩
    apply hx
    rw [← extChartAt_source J]
    exact e.map_target (ht hz)
  rw [← lintegral_indicator hm, riemannianVolumeMeasure_def,
    riemannianMeasure_lintegral_eq_chartLocalMeasure_of_hasCompactSupport
      (realMetric hb) (chartAtlasPOU J X) (chartAtlasPOU_isSubordinate J X) a hH
        (HasCompactSupport.of_compactSpace _) hzero,
    chartLocalMeasure_lintegral (realMetric hb) a hH]
  conv_rhs =>
    rw [← inter_eq_self_of_subset_left ht, ← setLIntegral_indicator hs]
  apply setLIntegral_congr_fun (measurableSet_extChartAt_target (I := J) a)
  intro z hz
  by_cases h : z ∈ s
  · rw [indicator_of_mem h]
    change _ * H (e.symm z) = _
    rw [show H (e.symm z) = G (e.symm z) from indicator_of_mem (mem_image_of_mem _ h) _]
    rfl
  have hn : e.symm z ∉ e.symm '' s := by
    rintro ⟨y, hy, he⟩
    exact h ((e.symm.injOn (ht hy) hz he) ▸ hy)
  rw [indicator_of_notMem h]
  change _ * H (e.symm z) = 0
  rw [show H (e.symm z) = 0 from indicator_of_notMem hn _, mul_zero]

/-- The signed integrand has finite absolute integral, even for a noncompact
chart piece. This follows by transporting the norm integral from the manifold. -/
theorem chart_integrable_density_mul (hb : IsKahler b) (a : X) {s : Set E}
    (hs : @MeasurableSet E (borel E) s) (ht : s ⊆ (extChartAt J a).target)
    {F : X → ℝ} (hF : Continuous F) :
    IntegrableOn (fun z ↦ chartDensityOnE (realMetric hb) a z *
      F ((extChartAt J a).symm z)) s ν := by
  have hi : IntegrableOn F ((extChartAt J a).symm '' s) μ(hb) :=
    (integrable_of_continuous_riemannianVolumeMeasure (realMetric hb) hF).integrableOn
  have hc := (chartDensityOnE_contDiffOn (realMetric hb) a).continuousOn.mono ht
  have hcomp := hF.comp_continuousOn ((continuousOn_extChartAt_symm a).mono ht)
  refine ⟨(hc.mul hcomp).aestronglyMeasurable hs, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hnorm := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  rw [chart_lintegral_density_mul hb a hs ht (fun x ↦ ENNReal.ofReal ‖F x‖)
    (ENNReal.measurable_ofReal.comp hF.measurable.norm)] at hnorm
  refine lt_of_eq_of_lt (lintegral_congr ?_) hnorm
  intro z
  have hp : 0 ≤ chartDensityOnE (realMetric hb) a z := Real.sqrt_nonneg _
  rw [norm_mul, Real.norm_eq_abs (chartDensityOnE _ _ _), abs_of_nonneg hp, ENNReal.ofReal_mul hp]

/-- Change of variables for a real-valued continuous function on a compact
Kähler manifold, on every Borel subset of the chart target. -/
theorem chart_integral_density_mul (hb : IsKahler b) (a : X) {s : Set E}
    (hs : @MeasurableSet E (borel E) s) (ht : s ⊆ (extChartAt J a).target)
    {F : X → ℝ} (hF : Continuous F) :
    (∫ x in (extChartAt J a).symm '' s, F x ∂μ(hb)) =
      ∫ z in s, chartDensityOnE (realMetric hb) a z * F ((extChartAt J a).symm z) ∂ν := by
  have hi : IntegrableOn F ((extChartAt J a).symm '' s) μ(hb) :=
    (integrable_of_continuous_riemannianVolumeMeasure (realMetric hb) hF).integrableOn
  have hp (z : E) : 0 ≤ chartDensityOnE (realMetric hb) a z := Real.sqrt_nonneg _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (chart_integrable_density_mul hb a hs ht hF),
    chart_lintegral_density_mul hb a hs ht (fun x ↦ ENNReal.ofReal (F x))
      (ENNReal.measurable_ofReal.comp hF.measurable),
    chart_lintegral_density_mul hb a hs ht (fun x ↦ ENNReal.ofReal (-F x))
      (ENNReal.measurable_ofReal.comp hF.measurable.neg)]
  simp_rw [← mul_neg, ENNReal.ofReal_mul (hp _)]

end KAWA.CT
