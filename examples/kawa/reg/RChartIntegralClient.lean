module

import RChartIntegral
import Mathlib.Util.AssertNoSorry

/-!
# Signed relative determinants on measurable coordinate pieces

The tested form q is arbitrary. Positivity is required only for the background.
-/

noncomputable section
namespace KAWA.CT

open MeasureTheory DifferentialGeometry Set IsManifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open scoped Manifold ContDiff

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms m Y)}
attribute [local instance] realEuclideanModel_manifold
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "J" => realEuclideanModel m
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J Y (realMetric h)
local notation "ν" => modelHaar («E» := E)

set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example (hb : IsKahler b) (q : ↥(closedForms m Y)) (a : Y)
    {s : Set E} (hs : MeasurableSet s) (ht : s ⊆ (extChartAt J a).target) :
    MeasurableSet ((extChartAt J a).symm '' s) ∧
      IntegrableOn (fun z ↦ chartDensityOnE (realMetric hb) a z *
        relativeDet hb q ((extChartAt J a).symm z)) s ν ∧
      (∫ x in (extChartAt J a).symm '' s, relativeDet hb q x ∂μ(hb)) =
        ∫ z in s, chartDensityOnE (realMetric hb) a z *
          relativeDet hb q ((extChartAt J a).symm z) ∂ν :=
  ⟨measurableSet_chart_symm_image a hs ht,
    chart_integrable_density_mul hb a hs ht (continuous_relativeDet hb q),
    chart_integral_density_mul hb a hs ht (continuous_relativeDet hb q)⟩

assert_no_sorry measurableSet_chart_symm_image
assert_no_sorry chart_lintegral_density_mul
assert_no_sorry chart_integrable_density_mul
assert_no_sorry chart_integral_density_mul

end KAWA.CT
