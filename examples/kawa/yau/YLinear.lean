module

public import MScalarRigidity
public import YUnique
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import LeanGeometry.Bridges.Kahler.Poisson
import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-!
# Smooth solvability of the normalized logarithmic first variation

The variation may be taken at any Kähler metric and with a different
reference volume. The constant parameter absorbs the mean, and imposing
zero mean on the potential removes the remaining kernel on a connected
manifold. The derivative here is a pointwise directional derivative.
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

/-- The pointwise first variation of the logarithmic determinant plus a
varying normalization constant, without a trace-free restriction. -/
theorem log_derivative (hp : IsKahler p) (hq : IsKahler q)
    (g : FunR) (c : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ Real.log (relativeDet hp (q + t • ddC n X g) x) + t * c)
      (metricTrace hq (ddC n X g) x + c) 0 := by
  have hv : HasDerivAt (fun t : ℝ ↦ relativeDet hp (q + t • ddC n X g) x)
      (relativeDet hp q x * metricTrace hq (ddC n X g) x) 0 := by
    simpa only [zero_smul, add_zero] using
      relativeDet_variation hp (b := q) (a := ddC n X g) (t := 0)
        (by simpa only [zero_smul, add_zero] using hq) x
  have hpos := (det_pos hp hq x).ne'
  have h := (hv.log (by simpa only [zero_smul, add_zero] using hpos)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const c)
  simpa only [zero_smul, add_zero, mul_div_cancel_left₀ _ hpos, one_mul] using! h

variable [NeZero n] [ConnectedSpace X]

/-- Inverting the augmented complex Laplacian on smooth functions. The
mean-zero convention and constant use the varying metric itself. -/
theorem normalized_trace_unique (hq : IsKahler q) (f : FunR) :
    ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧
      ∀ x, metricTrace hq (ddC n X z.1) x + z.2 = f x := by
  let : IsFiniteMeasure μ(hq) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) :=
    realEuclideanModel_finrank_ne_zero n
  have hv := mass_positive hq (f := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
  rw [integral_const, smul_eq_mul, mul_one] at hv
  let c := (∫ x, f x ∂μ(hq)) / μ(hq).real univ
  have hc : c * μ(hq).real univ = ∫ x, f x ∂μ(hq) := div_mul_cancel₀ _ hv.ne'
  let F := (2 : ℝ) • (f - c • (1 : FunR))
  have hF : (∫ x, smoothRealModelEquiv F x ∂μ(hq)) = 0 := by
    have hf := integrable_of_continuous_riemannianVolumeMeasure (realMetric hq)
      f.contMDiff.continuous
    change (∫ x, (2 : ℝ) * (f x - c * 1) ∂μ(hq)) = 0
    simp_rw [mul_one]
    rw [integral_const_mul, integral_sub hf (integrable_const c), integral_const, smul_eq_mul,
      mul_comm _ c, hc, sub_self, mul_zero]
  obtain ⟨u, ⟨hu₀, hu⟩, huniq⟩ :=
    DifferentialGeometry.Analysis.Elliptic.Poisson.existsUnique_meanZero_smooth_poisson
      (I := realEuclideanModel n) (realMetric hq) (smoothRealModelEquiv F) hF
  obtain ⟨g, rfl⟩ := smoothRealModelEquiv.surjective u
  refine ⟨(g, c), ⟨hu₀, fun x ↦ ?_⟩, ?_⟩
  · have he := hu x
    rw [Δ_g_def, divergenceG_gradG_eq_twice_complexLaplacian, complexLaplacian_eq_trace] at he
    change 2 * metricTrace hq (ddC n X g) x = 2 * (f x - c * 1) at he
    rw [mul_one] at he
    exact eq_sub_iff_add_eq.mp (mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0) he)
  rintro ⟨w, d⟩ ⟨hw₀, hw⟩
  change ∀ x, metricTrace hq (ddC n X w) x + d = f x at hw
  have hdc : d = c := by
    have hi := integrable_of_continuous_riemannianVolumeMeasure (realMetric hq)
      (metricTrace hq (ddC n X w)).contMDiff.continuous
    have h := integral_congr_ae (μ := μ(hq)) (Eventually.of_forall hw)
    rw [integral_add hi (integrable_const d), integral_metricTrace_exact hq (isExactForm_ddC w),
      zero_add, integral_const, smul_eq_mul, mul_comm _ d, ← hc] at h
    exact mul_right_cancel₀ hv.ne' h
  subst d
  refine Prod.ext (smoothRealModelEquiv.injective (huniq (smoothRealModelEquiv w)
    ⟨hw₀, fun x ↦ ?_⟩)) rfl
  rw [Δ_g_def, divergenceG_gradG_eq_twice_complexLaplacian, complexLaplacian_eq_trace]
  change 2 * metricTrace hq (ddC n X w) x = 2 * (f x - c * 1)
  rw [mul_one, eq_sub_iff_add_eq.mpr (hw x)]

/-- Every smooth target is the logarithmic first variation in exactly one
normalized smooth potential direction and one constant direction. -/
theorem normalized_log_derivative_unique (hp : IsKahler p) (hq : IsKahler q) (f : FunR) :
    ∃! z : FunR × ℝ, (∫ x, z.1 x ∂μ(hq)) = 0 ∧
      ∀ x, HasDerivAt (fun t : ℝ ↦
        Real.log (relativeDet hp (q + t • ddC n X z.1) x) + t * z.2) (f x) 0 := by
  obtain ⟨z, ⟨hm, he⟩, hu⟩ := normalized_trace_unique hq f
  refine ⟨z, ⟨hm, fun x ↦ ?_⟩, ?_⟩
  · rw [← he x]
    exact log_derivative hp hq z.1 z.2 x
  rintro w ⟨hw, h⟩
  exact hu w ⟨hw, fun x ↦ (log_derivative hp hq w.1 w.2 x).unique (h x)⟩

end KAWA.Yau
