module

public import LeanWorkspace.KAWA.FlowEvolution
public import LeanWorkspace.KAWA.MetricTracePositive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # KAWA §3.4. Time variation of the trace against the initial metric -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

theorem IsKahlerRicciFlow.hasDerivWithinAt_trace (hw : IsKahlerRicciFlow w₀ w T)
    (h₀ : IsKahler w₀) (ht : t ∈ Ico 0 T) (hp : IsKahler (w t)) (x : X) :
    HasDerivWithinAt (fun s ↦ metricTrace h₀ (w s) x)
      (-metricTrace h₀ (ricciForm (w t) hp) x) (Ico 0 T) t := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let L := Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let A := (LinearMap.mulLeft ℝ (metricMatrix w₀ e (e.val x))⁻¹).toContinuousLinearMap
  let P := L.comp A
  have he (a : ↥(closedForms n X)) : metricTrace h₀ a x = P (metricMatrix a e (e.val x)) := by
    have h := metricTrace_apply h₀ a e hz
    rw [e.val.left_inv hx] at h
    have hr := congrArg Complex.re h
    exact hr
  simp only [he]
  rw [← map_neg]
  exact P.hasFDerivAt.comp_hasDerivWithinAt t (hw.hasDerivWithinAt_metricMatrix ht hp e hz)

theorem IsKahlerRicciFlow.deriv_log_trace [NeZero n] (hw : IsKahlerRicciFlow w₀ w T)
    (h₀ : IsKahler w₀) (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (x : X) :
    deriv (fun s ↦ Real.log (metricTrace h₀ (w s) x)) t =
      -metricTrace h₀ (ricciForm (w t) hp) x / metricTrace h₀ (w t) x := by
  exact (((hw.hasDerivWithinAt_trace h₀ ⟨ht.1.le,ht.2⟩ hp x).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)).log (metricTrace_pos h₀ hp x).ne').deriv

end KAWA
