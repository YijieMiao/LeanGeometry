module

public import LeanGeometry.Geometry.Kahler.VolumeRigidity
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction

/-! # Integrating a volume on a dense chart for KAWA Example 3.12 -/

public section
noncomputable section
namespace KAWA
open MeasureTheory Filter Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
local notation "E" => EuclideanSpace ℂ (Fin 1)
local notation "V" => (Fin 1 → ℂ)
set_option maxHeartbeats 1000000


attribute [local instance] realEuclideanModel_manifold
local notation "J" => realEuclideanModel 1
variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms 1 X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem curve_chart_integral (hw : IsKahler w) (a : X) (F : X → ℝ≥0∞)
    (hF : Measurable F) (hs : ∀ x, x ∉ (chartAt V a).source → F x = 0) :
    (∫⁻ x, F x ∂μ(hw)) =
      ∫⁻ y in (extChartAt J a).target,
        ENNReal.ofReal (chartDensity (realMetric hw) a ((extChartAt J a).symm y)) *
          F ((extChartAt J a).symm y) ∂(modelHaar («E» := E)) := by
  rw [riemannianVolumeMeasure_def,
    riemannianMeasure_lintegral_eq_chartLocalMeasure_of_hasCompactSupport
      (realMetric hw) (chartAtlasPOU J X) (chartAtlasPOU_isSubordinate J X) a hF
        (HasCompactSupport.of_compactSpace _) hs]
  exact chartLocalMeasure_lintegral (realMetric hw) a hF

private theorem curve_point_null (hw : IsKahler w) (p : X) :
    μ(hw) {p} = 0 := by
  let F : X → ℝ≥0∞ := ({p} : Set X).indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator (measurableSet_singleton _)
  have hs (x : X) (h : x ∉ (chartAt V p).source) : F x = 0 :=
    indicator_of_notMem (fun (hx : x ∈ ({p} : Set X)) ↦
      h ((mem_singleton_iff.mp hx).symm ▸ mem_chart_source V p)) _
  rw [← lintegral_indicator_one (measurableSet_singleton p)]
  change (∫⁻ x, F x ∂μ(hw)) = 0
  rw [curve_chart_integral hw p F hF hs]
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
  have hm := (measurableSet_extChartAt_target (I := J) p)
  have hn : ∀ᵐ y ∂(modelHaar («E» := E)), y ≠ extChartAt J p p :=
    ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hn] with y hy hne
  have he : (extChartAt J p).symm y ≠ p := by
    intro h
    exact hne (((extChartAt J p).right_inv hy).symm.trans (congrArg (extChartAt J p) h))
  rw [show F _ = 0 from indicator_of_notMem (mem_singleton_iff.not.mpr he) _,mul_zero]

private theorem curve_chart_mass (hw : IsKahler w) (a p : X)
    (he : (chartAt V a).source = {p}ᶜ) (ht : (chartAt V a).target = univ) :
    μ(hw) univ = ∫⁻ y : E, ENNReal.ofReal
      (chartDensity (realMetric hw) a ((extChartAt J a).symm y)) ∂(modelHaar («E» := E)) := by
  let F : X → ℝ≥0∞ := ({p}ᶜ : Set X).indicator (fun _ ↦ 1)
  have hm := (measurableSet_singleton p).compl
  have hF : Measurable F := measurable_const.indicator hm
  have hs (x : X) (h : x ∉ (chartAt V a).source) : F x = 0 :=
    indicator_of_notMem (he ▸ h) _
  have ht' : (extChartAt J a).target = univ := by
    rw [extChartAt_target,ht,preimage_univ,univ_inter,ModelWithCorners.range_eq_univ]
  have ha : (∫⁻ x, F x ∂μ(hw)) = μ(hw) univ := by
    have hu : ∀ᵐ x ∂μ(hw), x ∈ ({p}ᶜ : Set X) :=
      ae_iff.mpr (by simp [curve_point_null hw p])
    refine (lintegral_congr_ae (g := fun _ ↦ 1) ?_).trans (by simp)
    filter_upwards [hu] with x hx
    exact indicator_of_mem hx _
  rw [← ha, curve_chart_integral hw a F hF hs, ht', Measure.restrict_univ]
  apply lintegral_congr
  intro y
  have hh := (extChartAt J a).map_target (show y ∈ (extChartAt J a).target by rw [ht']; trivial)
  rw [extChartAt_source, he] at hh
  rw [show F _ = 1 from indicator_of_mem hh _,mul_one]

end KAWA
