module

import KAWARegular

import Mathlib.Util.AssertNoSorry

/-! # Signed comparison in a fixed chart with two different background metrics -/

noncomputable section
namespace KAWA.CT
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder
attribute [local instance] realEuclideanModel_manifold

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b w : ↥(closedForms m Y)}
local notation "V" => (Fin m → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "J" => realEuclideanModel m

example (m : ℕ) : 0 < modelFactor m := modelFactor_pos m

example (hb : IsKahler b) (q : ↥(closedForms m Y)) (a : Y)
    {z : E} (hz : z ∈ (extChartAt J a).target) :
    chartDensityOnE (realMetric hb) a z * relativeDet hb q ((extChartAt J a).symm z) =
      modelFactor m * (metricMatrix q (achart V a) ((euclideanModelEquiv m).symm z)).det.re :=
  chartDensity_mul_relative hb q a hz

example (hb : IsKahler b) (hw : IsKahler w) (q : ↥(closedForms m Y)) (a : Y)
    {z : E} (hz : z ∈ (extChartAt J a).target) :
    chartDensityOnE (realMetric hb) a z * relativeDet hb q ((extChartAt J a).symm z) =
      chartDensityOnE (realMetric hw) a z * relativeDet hw q ((extChartAt J a).symm z) :=
  (chartDensity_mul_relative hb q a hz).trans (chartDensity_mul_relative hw q a hz).symm

example (hb : IsKahler b) (q : ↥(closedForms m Y)) (a : Y)
    {z : E} (hz : z ∈ (extChartAt J a).target)
    (hq : (metricMatrix q (achart V a) ((euclideanModelEquiv m).symm z)).det.re < 0) :
    chartDensityOnE (realMetric hb) a z * relativeDet hb q ((extChartAt J a).symm z) < 0 := by
  rw [chartDensity_mul_relative hb q a hz]
  exact mul_neg_of_pos_of_neg (modelFactor_pos m) hq

assert_no_sorry modelFactor_pos
assert_no_sorry chartDensity_eq_modelFactor_mul
assert_no_sorry chartDensity_mul_relative

end KAWA.CT
