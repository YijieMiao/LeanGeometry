module

public import LeanGeometry.Geometry.Kahler.MetricDensity
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! # Openness of the positive locus of a single closed form

As in KAWA's form openness argument, positivity is tested on the compact
unit sphere. Here the varying parameter is the base point in a fixed chart.
-/

public section
namespace KAWA.Yau
open Filter Set Matrix
open scoped Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- Local positivity of a closed real (1,1)-form persists in the chart.
The form may be degenerate or indefinite elsewhere. -/
theorem positive_near (a : ↥(closedForms n X)) (e : Chart n X) {x : X}
    (hx : x ∈ e.val.source) (h : (metricMatrix a e (e.val x)).PosDef) :
    ∀ᶠ y in 𝓝 x, (metricMatrix a e (e.val y)).PosDef := by
  have hz := e.val.map_source hx
  have hp := (positive_iff_sphere _).mp
    ((positive_iff_posDef (metricMatrix_isHermitian a e hz) (metricMatrix_eval a e hz)).mpr h)
  have ha : ContinuousAt (a.val e ∘ e.val) x :=
    (a.property.2.1 e _ hz).1.continuousAt.comp (e.val.continuousAt hx)
  have hv : Continuous (fun v : V ↦ ![v, Complex.I • v]) :=
    Continuous.matrixVecCons continuous_id (Continuous.matrixVecCons
      ((continuous_const (y := Complex.I)).smul (continuous_id (X := V))) continuous_const)
  have hu : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : V) 1,
      0 < a.val e (e.val y) ![v, Complex.I • v] := by
    refine (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually ?_
    intro v hvs
    have hcomp : ContinuousAt ((a.val e ∘ e.val) ∘ Prod.fst) (x,v) :=
      ha.comp continuousAt_fst
    have hc : ContinuousAt (fun p : X × V ↦ a.val e (e.val p.1) ![p.2, Complex.I • p.2]) (x,v) :=
      hcomp.eval (hv.comp continuous_snd).continuousAt
    exact hc.eventually (lt_mem_nhds (hp ⟨v, hvs⟩))
  filter_upwards [hu, e.val.open_source.mem_nhds hx] with y hy hys
  have hzy := e.val.map_source hys
  exact (positive_iff_posDef (metricMatrix_isHermitian a e hzy) (metricMatrix_eval a e hzy)).mp
    ((positive_iff_sphere _).mpr fun v ↦ hy v.val v.property)

end KAWA.Yau
