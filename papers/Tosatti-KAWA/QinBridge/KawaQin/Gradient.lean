module

public import LeanWorkspace.KAWA.RealGradient
public import KawaQin.Stokes
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity

/-!
# Riemannian gradient in terms of the Kähler contraction

For the metric g(u,v) = ω(u,iv), the dual field of dᶜφ is half the
Riemannian gradient. This compares the two *smooth sections*, including
the normalization in the real Euclidean model.
-/

public section
namespace KAWA

open Bundle
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {w : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

theorem gradG_eq_dual_globalDC (hw : IsKahler w) (φ : FunR) :
    gradG (I := J) (realMetric hw) (smoothRealModelEquiv φ) =
      (2 : ℝ) • kahlerDualField hw (globalDC n X φ) := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective (I := J) (realMetric hw) x
  apply LinearMap.ext
  intro v
  change (realMetric hw).inner x (gradFun (I := J) (realMetric hw)
    (smoothRealModelEquiv φ) x) v =
    (realMetric hw).inner x ((2 : ℝ) • kahlerDualField hw (globalDC n X φ) x) v
  rw [inner_gradFun, realMetric_inner_dual_globalDC]

/-- Divergence of the metric gradient with the same normalization.
Qin's scalar Laplacian is the left-hand side by definition. -/
theorem divergenceG_gradG_eq_twice_dual_globalDC (hw : IsKahler w) (φ : FunR) (x : X) :
    Local.Formula.divergenceG (realMetric hw)
      (gradG (I := J) (realMetric hw) (smoothRealModelEquiv φ)) x =
      2 * Local.Formula.divergenceG (realMetric hw) (kahlerDualField hw (globalDC n X φ)) x := by
  rw [gradG_eq_dual_globalDC, two_smul ℝ, Global.divergence_g_add, two_mul]

/-- The Laplace-Beltrami operator of g is twice the complex Laplacian,
at every point, including in dimension zero. -/
theorem divergenceG_gradG_eq_twice_complexLaplacian (hw : IsKahler w) (φ : FunR) (x : X) :
    Local.Formula.divergenceG (realMetric hw)
      (gradG (I := J) (realMetric hw) (smoothRealModelEquiv φ)) x =
      2 * complexLaplacian hw φ x := by
  rw [divergenceG_gradG_eq_twice_dual_globalDC, complexLaplacian_eq_trace]
  refine congrArg (fun t : ℝ => 2 * t) (kahler_divergence_eq_trace (a := ddC n X φ)
    hw (globalDC n X φ) ?_ x)
  intro e z hz
  rw [← exteriorDerivative_apply _ e hz, exteriorDerivative_globalDC]
  rfl

end KAWA
