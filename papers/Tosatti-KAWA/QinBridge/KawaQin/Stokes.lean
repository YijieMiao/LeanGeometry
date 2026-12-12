module

public import KawaQin.DualField
public import LeanWorkspace.KAWA.RealGram
public import LeanWorkspace.KAWA.RealMetric
public import LeanWorkspace.KAWA.TraceRigidity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Stokes for exact real (1,1)-forms and the scalar reduction in KAWA Lemma 2.1

The Riemannian metric and measure are constructed from the actual Kähler
form. No orientation, volume normalization, positive dimension, connectedness
or solvability assumption is needed for the results here.
-/

public section
namespace KAWA

open Bundle MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

/-- In every preferred chart the Gram matrix is the realification of
the original Hermitian matrix in the model basis used by the volume measure. -/
theorem realMetric_chartGram (hw : IsKahler w) (p : X) {x : X}
    (hx : x ∈ (chartAt V p).source) :
    chartGramMatrix (realMetric hw) p x =
      realGram ((chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv)
        (metricMatrix w (achart V p) (chartAt V p x)) := by
  apply Matrix.ext
  intro i j
  rw [chartGramMatrix_apply, Geometry.Coordinates.Frame.chartBasisVecFiber,
    Geometry.Coordinates.Frame.chartBasisVecFiber, realMetric_inner_chart hw hx,
    metricMatrix_eval w (achart V p) ((chartAt V p).map_source hx),
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]
  rfl

theorem realMetric_log_density (hw : IsKahler w) (p : X) {z : V}
    (hz : z ∈ (chartAt V p).target) :
    fderiv ℝ (fun y ↦ Real.log (chartDensityOnE (realMetric hw) p (euclideanModelEquiv n y))) z =
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w (achart V p) y).det.re) z := by
  let b := (chartModelBasis E).map (euclideanModelEquiv n).symm.toLinearEquiv
  rw [← realGram_log_fderiv b hw (achart V p) hz]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartAt V p).open_target.mem_nhds hz] with y hy
  have he : (extChartAt J p).symm (euclideanModelEquiv n y) = (chartAt V p).symm y := by
    change (chartAt V p).symm ((euclideanModelEquiv n).symm (euclideanModelEquiv n y)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [chartDensityOnE, he, chartDensity, realMetric_chartGram hw p ((chartAt V p).map_target hy),
    (chartAt V p).right_inv hy]

theorem kahler_divergence_eq_trace (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (ha : ∀ e z, z ∈ e.val.target → a.val e z = extDeriv (b.val e) z) (x : X) :
    Local.Formula.divergenceG (realMetric hw) (kahlerDualField hw b) x = metricTrace hw a x := by
  have hz := (chartAt V x).map_source (mem_chart_source V x)
  have h := kahlerDualField_divergence_sub_metricTrace (a := a) hw b (realMetric hw) x
    (ha (achart V x) _ hz)
  rw [realMetric_log_density hw x hz, sub_self] at h
  exact sub_eq_zero.mp h

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Stokes for traces of exact real (1,1)-forms with the Kähler volume measure. -/
theorem integral_metricTrace_exact (hw : IsKahler w) (ha : IsExactForm a) :
    (∫ x, metricTrace hw a x ∂(riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetric hw))) = 0 := by
  obtain ⟨b, hb⟩ := ha
  simp_rw [← kahler_divergence_eq_trace hw b hb]
  exact Global.integral_divergence_eq_zero_of_compact (realMetric hw) (kahlerDualField hw b)

/-- The full tensor equation is equivalent to its trace for every smooth
real function and every exact real (1,1)-form. -/
theorem exact_poisson_iff_ddC (hw : IsKahler w) (ha : IsExactForm a)
    (u : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) :
    complexLaplacian hw u = metricTrace hw a ↔ ddC n X u = a := by
  refine poisson_iff_ddC_of_stokes hw (fun b hb ↦ ?_) a ha u
  exact ⟨riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetric hb),
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _,
    riemannianVolumeMeasure_isOpenPosMeasure _, fun _ h ↦ integral_metricTrace_exact hb h⟩

/-- Exact primitive real (1,1)-forms on a compact Kähler manifold vanish. -/
theorem exact_primitive_eq_zero (hw : IsKahler w) (ha : IsExactForm a)
    (htr : metricTrace hw a = 0) : a = 0 := by
  have h := (exact_poisson_iff_ddC hw ha 0).mp ((map_zero _).trans htr.symm)
  exact h.symm.trans (map_zero _)

end KAWA
