module

public import GlobalCK
public import ShortTime
public import LeanGeometry.KahlerRicciFlow.TraceEstimate

/-!
# Application of both estimates on the maximal interval

In the contradiction argument of §3.4, (3.25) now gives (3.29)
directly from the gap hypothesis and the original evolution equation.
The positivity of the actual lifespan also follows from Theorem 3.5.
-/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}

theorem positive_flow_time (hb : IsKahler b) : 0 < flowTime b := by
  obtain ⟨T,hT,_,⟨w,_,hw⟩,_⟩ := short_time_existence (n := n) (X := X) ⟨b,hb⟩
  exact flowTime_pos_iff.mpr ⟨T,hT,w,hw⟩

theorem metric_estimates_of_time_gap (hb : IsKahler b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) (k : ℕ) :
    ∃ C : ℝ, ∀ w : ℝ → ↥(closedForms n X), IsKahlerRicciFlowOn b w (flowTime b) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < flowTime b →
        OpenDomain.formCKNorm b (w t) k univ ≤ C := by
  have hp := positive_flow_time hb
  have hfin := ne_top_of_lt hgap
  let T := (flowTime b).toReal
  have hT : 0 < T := ENNReal.toReal_pos hp.ne' hfin
  have he : ENNReal.ofReal T = flowTime b := ENNReal.ofReal_toReal hfin
  obtain ⟨N,hN,h⟩ := initial_metric_equivalence hb hp hgap
  obtain ⟨C,hC⟩ := OpenDomain.global_form_bounds hb hN k
  refine ⟨C,?_⟩
  intro w hw
  refine hC _ w hw ?_
  intro t ht ht'
  rw [← he] at ht'
  exact h w (hw T hT he.le) t ⟨ht,(ENNReal.ofReal_lt_ofReal_iff hT).mp ht'⟩

end KAWA
