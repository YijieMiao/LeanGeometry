module

public import MScalarRigidity
public import DifferentialGeometry.Analysis.Heat.Kernel.Representation
import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import LeanGeometry.Bridges.Kahler.Gradient
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Testing the integrated heat kernel against the Kähler Laplacian

For a stationary scalar field the inhomogeneous heat source is
minus twice the trace of the complex Hessian. Reflecting each time
interval changes from Duhamel time to heat time.
-/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

open DifferentialGeometry.Geometry.Operator
attribute [local instance] realEuclideanModel_finrank_ne_zero

private theorem source_reflection (hp : IsKahler p) {T : ℝ} (hT : 0 < T)
    (K : ℝ → X → ℝ) (f : X → ℝ) :
    (∫ s in Ioo (0 : ℝ) T, ∫ y, K (T - s) y * (-(2 * f y)) ∂μ(hp)) =
      -(2 * ∫ s in Ioc (0 : ℝ) T, ∫ y, K s y * f y ∂μ(hp)) := by
  let h (t : ℝ) := ∫ y, K t y * f y ∂μ(hp)
  have hreflect : (∫ s in Ioo (0 : ℝ) T, h (T - s)) = ∫ s in Ioc (0 : ℝ) T, h s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_comp_sub_left h T, sub_self, sub_zero,
      intervalIntegral.integral_of_le hT.le]
  simp_rw [mul_neg, mul_left_comm (K _ _) 2, integral_neg, integral_const_mul]
  exact congrArg (fun r ↦ -(2 * r)) hreflect

private theorem trace_identity (hp : IsKahler p) (g : FunR) (x : X) :
    ΔG (realMetric hp) (smoothRealModelEquiv g) x = 2 * metricTrace hp (ddC n X g) x := by
  rw [Δ_g_def, divergenceG_gradG_eq_twice_complexLaplacian, complexLaplacian_eq_trace]

local notation "J" => realEuclideanModel n

private theorem stationary_forcing (hp : IsKahler p) (g : FunR) {T : ℝ} (hT : 0 < T) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatForcedOnStationary
      (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed 0 T hT.le)
      (realMetric hp) (fun _ y ↦ -(2 * metricTrace hp (ddC n X g) y))
        (fun _ y ↦ g y) ∧
    ContinuousOn (fun q : ℝ × X ↦ -(2 * metricTrace hp (ddC n X g) q.2))
      (Icc (0 : ℝ) T ×ˢ univ) := by
  let u := fun (_ : ℝ) (y : X) ↦ g y
  let f := fun (_ : ℝ) (y : X) ↦ -(2 * metricTrace hp (ddC n X g) y)
  have hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g := (smoothRealModelEquiv g).contMDiff
  have hu : DifferentialGeometry.Analysis.Parabolic.IsHeatForcedOnStationary
      (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed 0 T hT.le)
      (realMetric hp) f u := by
    refine ⟨(hg.comp contMDiff_snd).contMDiffOn, (hg.continuous.comp continuous_snd).continuousOn,
      fun _ _ ↦ hg, ?_⟩
    intro t _ y
    have he : Family.laplacianAt
        (DifferentialGeometry.Geometry.Metric.Family.stationaryMetricFamily (realMetric hp))
          t (u t) y = 2 * metricTrace hp (ddC n X g) y :=
      (laplacianAt_eq_delta
        (DifferentialGeometry.Geometry.Metric.Family.stationaryMetricFamily (realMetric hp)) t
        hg rfl y).trans (trace_identity hp g y)
    rw [he, show f t y = -(2 * metricTrace hp (ddC n X g) y) from rfl, add_neg_cancel]
    exact hasDerivAt_const t (g y)
  have hf : ContinuousOn f.uncurry (Icc (0 : ℝ) T ×ˢ univ) :=
    (continuous_const.mul ((metricTrace hp (ddC n X g)).contMDiff.continuous.comp continuous_snd)).neg.continuousOn
  exact ⟨hu, hf⟩

open DifferentialGeometry.Analysis.Heat.Kernel

/-- The heat kernel integrated over the half-open interval tests twice
the Kähler Laplacian as the difference of positive-time smoothing and evaluation.
The factor two is the real Laplace-Beltrami normalization. -/
theorem heat_pairing_of_pos [NeZero n] (hp : IsKahler p) (g : FunR) (x : X)
    {T : ℝ} (hT : 0 < T) :
    2 * (∫ t in Ioc (0 : ℝ) T, ∫ y, heatKernel (realMetric hp) t x y *
      metricTrace hp (ddC n X g) y ∂μ(hp)) =
      (∫ y, heatKernel (realMetric hp) T x y * g y ∂μ(hp)) - g x := by
  obtain ⟨hu, hf⟩ := stationary_forcing hp g hT
  have h := heatDuhamel_eq_sub_integral_heatKernel_mul_of_continuous (realMetric hp)
    hT hu hf x
  rw [heatDuhamel, sub_zero] at h
  have he := source_reflection hp hT (fun t y ↦ heatKernel (realMetric hp) t x y)
    (metricTrace hp (ddC n X g))
  simpa only [neg_neg, neg_sub] using congrArg Neg.neg (he.symm.trans h)

/-- The unit-time pairing used for finite measures. -/
theorem heat_pairing [NeZero n] (hp : IsKahler p) (g : FunR) (x : X) :
    2 * (∫ t in Ioc (0 : ℝ) 1, ∫ y, heatKernel (realMetric hp) t x y *
      metricTrace hp (ddC n X g) y ∂μ(hp)) =
      (∫ y, heatKernel (realMetric hp) 1 x y * g y ∂μ(hp)) - g x :=
  heat_pairing_of_pos hp g x one_pos

end KAWA.Yau
