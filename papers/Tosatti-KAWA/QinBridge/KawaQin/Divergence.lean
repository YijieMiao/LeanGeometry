module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
public import DifferentialGeometry.Analysis.Calculus.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate trace formula for divergence on a boundaryless real manifold

Expand the density term in the coordinate formula of the Riemannian
divergence. The remaining sum of derivatives is the real trace in any
basis. No compactness or orientability is needed.
-/

public section
namespace KAWA

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Fields.Vector
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coordinate representative of a vector field, based at the chart centre. -/
@[expose] def fieldInChart (x : M) (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    E → E := fun y ↦ (trivializationAt E (TangentSpace I) x
      ⟨(extChartAt I x).symm y, U ((extChartAt I x).symm y)⟩).2

variable [I.Boundaryless]

theorem fieldInChart_differentiableAt (x : M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    DifferentiableAt ℝ (fieldInChart x U) y := by
  have he : fieldInChart x U = fun z ↦
      ∑ i, chartCoeffOnE x U i z • (chartModelBasis E i) := by
    funext z
    exact ((chartModelBasis E).sum_repr (fieldInChart x U z)).symm
  rw [he]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hc : ContDiffOn ℝ ∞ (chartCoeffOnE x U i) (extChartAt I x).target :=
    chartCoeffOnE_contDiffOn x U i
  exact (((hc y hy).contDiffAt ((isOpen_extChartAt_target (I := I) x).mem_nhds hy)).differentiableAt
    (by simp)).smul (differentiableAt_const _)

theorem divergenceG_eq_trace_add_log_density (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Formula.divergenceG g U x =
      LinearMap.trace ℝ E (fderiv ℝ (fieldInChart x U) (extChartAt I x x)).toLinearMap +
      fderiv ℝ (fun y ↦ Real.log (chartDensityOnE g x y)) (extChartAt I x x)
        (fieldInChart x U (extChartAt I x x)) := by
  let z := extChartAt I x x
  have hz : z ∈ (extChartAt I x).target := by simp [z]
  have hρ : chartDensityOnE g x z = chartDensity g x x := by
    change chartDensity g x ((extChartAt I x).symm z) = _
    simp [z]
  have hp : chartDensityOnE g x z ≠ 0 := by
    rw [hρ]
    exact (chartDensity_pos g x (x := x) (mem_chart_source H x)).ne'
  have hd : DifferentiableAt ℝ (chartDensityOnE g x) z :=
    (((chartDensityOnE_contDiffOn g x) z hz).contDiffAt
      ((isOpen_extChartAt_target (I := I) x).mem_nhds hz)).differentiableAt (by simp)
  have hs : (∑ i, chartCoeffOnE x U i z * partialDeriv i (chartDensityOnE g x) z) =
      fderiv ℝ (chartDensityOnE g x) z (fieldInChart x U z) := by
    conv_rhs => rw [← (chartModelBasis E).sum_repr (fieldInChart x U z), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [divergence_g_chart_product, trace_fderiv_eq_sum (chartModelBasis E)
    (fieldInChart_differentiableAt x U hz), hs, ← hρ,
    (hd.hasFDerivAt.log hp).fderiv, _root_.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm _ (chartDensityOnE g x z)⁻¹]
  rfl

end
end KAWA
