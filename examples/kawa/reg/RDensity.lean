module

public import LeanGeometry.Bridges.Kahler.Divergence
public import LeanGeometry.Geometry.Kahler.RelativeDet

/-!
# Signed chart densities of real closed (1,1)-forms

Only the reference form is Kähler. The Gram normalization comes from
the real model basis, so the same factor works for every chart of every
manifold of a fixed complex dimension. The comparison retains the sign
of the determinant of the second form, including at degenerate points.
-/

public section
noncomputable section
namespace KAWA.CT
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold

/-- Density of the identity Hermitian matrix in the fixed real model basis. -/
@[expose] def modelFactor (m : ℕ) : ℝ :=
  Real.sqrt (realGram ((chartModelBasis (EuclideanSpace ℂ (Fin m))).map
    (euclideanModelEquiv m).symm.toLinearEquiv) 1).det

theorem modelFactor_pos (m : ℕ) : 0 < modelFactor m :=
  Real.sqrt_pos.mpr (realGram_posDef _ Matrix.PosDef.one).det_pos

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms m Y)}
local notation "V" => (Fin m → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "J" => realEuclideanModel m

/-- The Riemannian chart density in the preferred complex coordinates. -/
theorem chartDensity_eq_modelFactor_mul (hb : IsKahler b) (a : Y) {z : E}
    (hz : z ∈ (extChartAt J a).target) :
    chartDensityOnE (realMetric hb) a z = modelFactor m *
      (metricMatrix b (achart V a) ((euclideanModelEquiv m).symm z)).det.re := by
  have hy : (euclideanModelEquiv m).symm z ∈ (chartAt V a).target := by
    rw [extChartAt_target] at hz
    exact hz.1
  have he : (extChartAt J a).symm z = (chartAt V a).symm ((euclideanModelEquiv m).symm z) := rfl
  rw [chartDensityOnE, he, chartDensity,
    realMetric_chartGram hb a ((chartAt V a).map_target hy), (chartAt V a).right_inv hy]
  exact realGram_density _ (metricMatrix_posDef hb (achart V a) hy)

/-- Cancellation of the Kähler denominator for a signed relative determinant.
The second form need not be positive or nondegenerate. -/
theorem chartDensity_mul_relative (hb : IsKahler b) (q : ↥(closedForms m Y))
    (a : Y) {z : E} (hz : z ∈ (extChartAt J a).target) :
    chartDensityOnE (realMetric hb) a z * relativeDet hb q ((extChartAt J a).symm z) =
      modelFactor m * (metricMatrix q (achart V a) ((euclideanModelEquiv m).symm z)).det.re := by
  let e := achart V a
  have hy : (euclideanModelEquiv m).symm z ∈ e.val.target := by
    rw [extChartAt_target] at hz
    exact hz.1
  have he : (extChartAt J a).symm z = e.val.symm ((euclideanModelEquiv m).symm z) := rfl
  rw [chartDensity_eq_modelFactor_mul hb a hz, he,
    relativeDet_chart hb q e (e.val.map_target hy), e.val.right_inv hy, mul_assoc,
    mul_div_cancel₀ _ (metricMatrix_det_pos hb e hy).ne']

end KAWA.CT
