module

public import FSIntegralRadial
import all FSIntegralGram
import all FSIntegralChart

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

/-- Normalize the Fubini–Study density in an affine chart covering a compact
Kähler curve except for a single point, as in KAWA Example 3.12. -/
theorem fs_integral (hw : IsKahler w) (a p : X)
    (he : (chartAt V a).source = {p}ᶜ) (ht : (chartAt V a).target = univ)
    (hd : ∀ z, (kahlerVolume w hw).density (achart V a) z = (1 + ‖z 0‖ ^ 2)⁻¹ ^ 2) :
    kahlerMetricVolume hw = 2 * Real.pi := by
  let b := (chartModelBasis E).map (euclideanModelEquiv 1).symm.toLinearEquiv
  let c := Real.sqrt (realGram b 1).det
  let f : E → ℝ := fun y ↦ (1 + ‖y‖ ^ 2)⁻¹ ^ 2
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hs (y : E) :
      chartDensity (realMetric hw) a ((extChartAt J a).symm y) = c * f y := by
    let z := (euclideanModelEquiv 1).symm y
    have hz : z ∈ (chartAt V a).target := by rw [ht]; trivial
    have hsymm : (extChartAt J a).symm y = (chartAt V a).symm z := rfl
    rw [hsymm,chartDensity,realMetric_chartGram hw a ((chartAt V a).map_target hz),
      (chartAt V a).right_inv hz,realGram_density b (metricMatrix_posDef hw (achart V a) hz)]
    have hd' := hd z
    rw [kahlerVolume_apply hw (achart V a) hz] at hd'
    have hnorm : ‖y‖ = ‖z 0‖ := by
      rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]
      rfl
    unfold f
    rw [hnorm]
    simpa only [Nat.factorial_one,Nat.cast_one,one_mul] using congrArg (c * ·) hd'
  have hm : μ(hw) univ =
      ∫⁻ y, ENNReal.ofReal (f y) ∂((2 : ℝ≥0∞) • (volume : Measure E)) := by
    have hh : (2 : ℝ≥0∞) • (volume : Measure E) =
        ENNReal.ofReal c • (modelHaar («E» := E)) := fs_haar_normalization
    rw [curve_chart_mass hw a p he ht, hh, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun y ↦ by rw [hs,ENNReal.ofReal_mul hc]
  have hcont : Continuous f := by
    unfold f
    fun_prop (disch := intro x; positivity)
  have hdim : Module.finrank ℝ E = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E]
    simp [Complex.finrank_real_complex]
  have hi : (∫ y, f y ∂((2 : ℝ≥0∞) • (volume : Measure E))) = 2 * Real.pi := by
    rw [integral_smul_measure,smul_eq_mul]
    have h := fs_integral_euclidean hdim
    change (∫ y, f y) = Real.pi at h
    rw [h]
    norm_num
  rw [kahlerMetricVolume,integral_const,smul_eq_mul,mul_one,measureReal_def,hm,← hi]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hcont.aestronglyMeasurable).symm

/-- In complex dimension one the top-power integral coincides with
the Riemannian volume. This is the integral ∫ ω_FS in the lecture. -/
theorem fs_topPowerIntegral (hw : IsKahler w) (a p : X)
    (he : (chartAt V a).source = {p}ᶜ) (ht : (chartAt V a).target = univ)
    (hd : ∀ z, (kahlerVolume w hw).density (achart V a) z = (1 + ‖z 0‖ ^ 2)⁻¹ ^ 2) :
    topPowerIntegral hw w = 2 * Real.pi := by
  rw [topPowerIntegral_eq_volume hw hw, Nat.factorial_one, Nat.cast_one, one_mul]
  exact fs_integral hw a p he ht hd

end KAWA
