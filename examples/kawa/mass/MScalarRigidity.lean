module

public import MTracePotential
import LeanGeometry.Bridges.Kahler.Poisson
import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import Mathlib.Tactic.Ring

/-!
# Scalar trace rigidity on a connected compact Kähler manifold

The Poisson equation realizes every centered test as a trace of a
complex Hessian. Stokes determines the constant summand, so even
algebraic linear functionals agreeing on these traces differ only by a
multiple of integration against the reference volume.
-/

public section
namespace KAWA.Mass
open MeasureTheory DifferentialGeometry Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

private theorem total_volume_ne_zero (hp : IsKahler p) : μ(hp).real univ ≠ 0 := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : μ(hp).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  exact (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ(hp) univ_nonempty)
    (measure_ne_top _ _)).ne'

variable [NeZero n]

/-- Every smooth scalar test is a complex Laplacian plus a constant.
The real Poisson equation uses twice the centered right hand side. -/
theorem exists_trace_ddC_add_const (hp : IsKahler p) (f : FunR) :
    ∃ (g : FunR) (c : ℝ), f = metricTrace hp (ddC n X g) + c • (1 : FunR) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) :=
    realEuclideanModel_finrank_ne_zero n
  let c := (∫ x, f x ∂μ(hp)) / μ(hp).real univ
  let q := (2 : ℝ) • (f - c • (1 : FunR))
  have hc : c * μ(hp).real univ = ∫ x, f x ∂μ(hp) :=
    div_mul_cancel₀ _ (total_volume_ne_zero hp)
  have hq : (∫ x, smoothRealModelEquiv q x ∂μ(hp)) = 0 := by
    have hf := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      f.contMDiff.continuous
    change (∫ x, (2 : ℝ) * (f x - c * 1) ∂μ(hp)) = 0
    simp_rw [mul_one]
    rw [integral_const_mul, integral_sub hf (integrable_const c), integral_const, smul_eq_mul,
      mul_comm _ c, hc, sub_self, mul_zero]
  obtain ⟨u, ⟨_, hu⟩, _⟩ :=
    DifferentialGeometry.Analysis.Elliptic.Poisson.existsUnique_meanZero_smooth_poisson
      (I := realEuclideanModel n) (realMetric hp) (smoothRealModelEquiv q) hq
  obtain ⟨g, rfl⟩ := smoothRealModelEquiv.surjective u
  refine ⟨g, c, (sub_eq_iff_eq_add.mp ?_)⟩
  refine ContMDiffMap.ext fun x => ?_
  have he := hu x
  rw [Δ_g_def, divergenceG_gradG_eq_twice_complexLaplacian, complexLaplacian_eq_trace] at he
  exact (mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) he).symm

/-- Equality on all traces of smooth complex Hessians determines a scalar
linear functional up to addition of a constant times the volume integral. -/
theorem eq_add_integral_of_trace_ddC_eq (hp : IsKahler p) (U W : FunR →ₗ[ℝ] ℝ)
    (h : ∀ g : FunR, U (metricTrace hp (ddC n X g)) = W (metricTrace hp (ddC n X g))) :
    ∃ C : ℝ, ∀ f : FunR, U f = W f + C * ∫ x, f x ∂μ(hp) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let C := (U 1 - W 1) / μ(hp).real univ
  have hC : C * μ(hp).real univ = U 1 - W 1 := div_mul_cancel₀ _ (total_volume_ne_zero hp)
  refine ⟨C, fun f => ?_⟩
  obtain ⟨g, c, hf⟩ := exists_trace_ddC_add_const hp f
  have hi : (∫ x, f x ∂μ(hp)) = μ(hp).real univ * c := by
    have hd := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      (metricTrace hp (ddC n X g)).contMDiff.continuous
    rw [hf]
    change (∫ x, metricTrace hp (ddC n X g) x + c * 1 ∂μ(hp)) = _
    simp_rw [mul_one]
    rw [integral_add hd (integrable_const c), integral_metricTrace_exact hp (isExactForm_ddC g),
      zero_add, integral_const, smul_eq_mul]
  rw [hi, ← mul_assoc, hC, hf, map_add, map_add, h, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end KAWA.Mass
