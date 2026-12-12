module

public import LeanWorkspace.KAWA.DualField
public import LeanWorkspace.KAWA.TraceDivergence
public import KawaQin.Divergence

/-!
# Divergence of the field dual to a one-form

Here g is any smooth real Riemannian metric. In the original complex chart
the trace term of its divergence is independent of g. The other term is a
directional derivative of the log of the Riemannian volume density.
-/

public section
namespace KAWA

open Bundle Filter DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n

theorem kahlerDualField_divergence (hw : IsKahler w) (b : ↥(smoothOneForms n X))
    (g : SmoothRiemannianMetric J X) (x : X) :
    Formula.divergenceG g (kahlerDualField hw b) x =
      LinearMap.trace ℝ V
        (fderiv ℝ (kahlerDual hw b (achart V x)) (chartAt V x x)).toLinearMap +
      fderiv ℝ (fun y ↦ Real.log (chartDensityOnE g x (euclideanModelEquiv n y)))
        (chartAt V x x) (kahlerDual hw b (achart V x) (chartAt V x x)) := by
  let q := euclideanModelEquiv n
  let z := chartAt V x x
  let U := kahlerDual hw b (achart V x)
  have hz : z ∈ (chartAt V x).target := (chartAt V x).map_source (mem_chart_source V x)
  have he : fieldInChart x (kahlerDualField hw b) =ᶠ[𝓝 (q z)] q ∘ U ∘ q.symm :=
    kahlerDualField_model_germ hw b x hz
  rw [divergenceG_eq_trace_add_log_density, show extChartAt J x x = q z by rfl,
    he.fderiv_eq, he.self_of_nhds, trace_fderiv_conj, Function.comp_apply,
    Function.comp_apply, q.symm_apply_apply]
  have hd := q.comp_right_fderiv (f := fun y ↦ Real.log (chartDensityOnE g x y)) (x := z)
  exact congrArg (fun L : V →L[ℝ] ℝ ↦ LinearMap.trace ℝ V
    (fderiv ℝ U z).toLinearMap + L (U z)) hd.symm

/-- For any choice of real metric, the discrepancy is exactly the difference
of the derivatives of the two log densities. -/
theorem kahlerDualField_divergence_sub_metricTrace (hw : IsKahler w)
    (b : ↥(smoothOneForms n X)) (g : SmoothRiemannianMetric J X) (x : X)
    (ha : a.val (achart V x) (chartAt V x x) =
      extDeriv (b.val (achart V x)) (chartAt V x x)) :
    Formula.divergenceG g (kahlerDualField hw b) x - metricTrace hw a x =
      fderiv ℝ (fun y ↦ Real.log (chartDensityOnE g x (euclideanModelEquiv n y)))
        (chartAt V x x) (kahlerDual hw b (achart V x) (chartAt V x x)) -
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w (achart V x) y).det.re)
        (chartAt V x x) (kahlerDual hw b (achart V x) (chartAt V x x)) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  have hb : b.val e =ᶠ[𝓝 (e.val x)] fun y ↦ (w.val e y).curryLeft (kahlerDual hw b e y) := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    exact (kahlerDual_contraction hw b e hy).symm
  have ht := metricTrace_extDeriv_eq_divergence (a := a) hw b e hz
    ((kahlerDual_smooth hw b e hz).differentiableAt (by simp)) hb ha
  rw [e.val.left_inv hx] at ht
  rw [kahlerDualField_divergence, ht]
  exact add_sub_add_left_eq_sub _ _ _

end KAWA
