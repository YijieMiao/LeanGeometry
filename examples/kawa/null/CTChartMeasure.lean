module

public import LeanGeometry.Geometry.Kahler.TopPower
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
public import CTLogModel

/-! # Transfer of integrability and almost-everywhere assertions on compact chart pieces -/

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
  {p : ↥(closedForms n X)}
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

theorem compact_chart_lintegral (hp : IsKahler p) (a : X)
    {K : Set E} (hk : IsCompact K) (ht : K ⊆ (extChartAt J a).target)
    (F : X → ℝ≥0∞) (hF : @Measurable X _ (borel X) _ F) :
    (∫⁻ x in (extChartAt J a).symm '' K, F x ∂μ(hp)) =
      ∫⁻ y in K, ENNReal.ofReal (chartDensityOnE (realMetric hp) a y) *
        F ((extChartAt J a).symm y) ∂ν := by
  let e := extChartAt J a
  have hw : MeasurableSet (e.symm '' K) :=
    (hk.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono ht)).measurableSet
  let G := (e.symm '' K).indicator F
  have hg : Measurable G := hF.indicator hw
  have hs (x : X) (hx : x ∉ (chartAt V a).source) : G x = 0 := by
    apply indicator_of_notMem
    rintro ⟨y,hy,rfl⟩
    apply hx
    rw [← extChartAt_source J]
    exact e.map_target (ht hy)
  rw [← lintegral_indicator hw,riemannianVolumeMeasure_def,
    riemannianMeasure_lintegral_eq_chartLocalMeasure_of_hasCompactSupport
      (realMetric hp) (chartAtlasPOU J X) (chartAtlasPOU_isSubordinate J X) a hg
        (HasCompactSupport.of_compactSpace _) hs,
    chartLocalMeasure_lintegral (realMetric hp) a hg]
  conv_rhs =>
    rw [← inter_eq_self_of_subset_left ht,← setLIntegral_indicator hk.measurableSet]
  apply setLIntegral_congr_fun (measurableSet_extChartAt_target (I := J) a)
  intro y hy
  by_cases h : y ∈ K
  · rw [indicator_of_mem h]
    change _ * G (e.symm y) = _
    rw [show G (e.symm y) = F (e.symm y) from indicator_of_mem (mem_image_of_mem _ h) _]
    rfl
  have hn : e.symm y ∉ e.symm '' K := by
    rintro ⟨z,hz,he⟩
    have heq := e.symm.injOn (ht hz) hy he
    exact h (heq ▸ hz)
  rw [indicator_of_notMem h]
  change _ * G (e.symm y) = 0
  rw [show G (e.symm y) = 0 from indicator_of_notMem hn _,mul_zero]


theorem compact_chart_ae (hp : IsKahler p) (a : X)
    {K : Set E} (hk : IsCompact K) (ht : K ⊆ (extChartAt J a).target)
    {S : Set X} (hS : @MeasurableSet X (borel X) S)
    (h : ∀ᵐ y ∂((ν).restrict K), (extChartAt J a).symm y ∉ S) :
    ∀ᵐ x ∂(μ(hp).restrict ((extChartAt J a).symm '' K)), x ∉ S := by
  rw [ae_iff]
  simp only [not_not,ofPred_mem_eq]
  rw [← lintegral_indicator_one hS]
  have hf : Measurable (S.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hS
  rw [compact_chart_lintegral hp a hk ht _ hf]
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
  filter_upwards [h] with y hy
  rw [indicator_of_notMem hy,mul_zero]

theorem compact_chart_integrable (hp : IsKahler p) (a : X)
    {K : Set E} (hk : IsCompact K) (ht : K ⊆ (extChartAt J a).target)
    {F : X → ℝ} (hF : @Measurable X _ (borel X) _ F)
    (h : IntegrableOn (F ∘ (extChartAt J a).symm) K ν) :
    IntegrableOn F ((extChartAt J a).symm '' K) μ(hp) := by
  refine ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  rw [compact_chart_lintegral hp a hk ht (fun x ↦ ENNReal.ofReal ‖F x‖) (ENNReal.measurable_ofReal.comp hF.norm)]
  have hc := (chartDensityOnE_contDiffOn (realMetric hp) a).continuousOn.mono ht
  have hi := IntegrableOn.continuousOn_mul hc h hk
  refine lt_of_eq_of_lt (lintegral_congr ?_) ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  intro y
  have hpos : 0 ≤ chartDensityOnE (realMetric hp) a y := Real.sqrt_nonneg _
  rw [norm_mul,Real.norm_eq_abs (chartDensityOnE _ _ _),abs_of_nonneg hpos,
    ENNReal.ofReal_mul hpos]
  rfl

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
theorem compact_chart_mem (a : X) {K : Set E} (hk : K ∈ 𝓝 (extChartAt J a a)) :
    (extChartAt J a).symm '' K ∈ 𝓝 a := by
  have he := continuousAt_extChartAt (I := J) a
  filter_upwards [he.preimage_mem_nhds hk,(chartAt V a).open_source.eventually_mem
    (mem_chart_source V a)] with x hx hx'
  exact ⟨_,hx,(extChartAt J a).left_inv (by rwa [extChartAt_source])⟩

end KAWA.CT
