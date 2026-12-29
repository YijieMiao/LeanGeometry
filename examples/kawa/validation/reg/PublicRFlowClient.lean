module

import KAWARegular

import Mathlib.Util.AssertNoSorry

/-! # Tests through the public entry, using the Ricci representative -/

noncomputable section
namespace KAWA.CT
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

example [PreconnectedSpace X] (hp : IsKahler p)
    (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (hn : ¬ ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, C⁻¹ ≤ flowVol hp w t) :
    singularitySet w T = integralNull (p - T • ricciForm p hp) ∧
    integralNull (p - T • ricciForm p hp) = univ ∧
    IsAnalyticSubvariety (Fin n → ℂ) (singularitySet w T) :=
  collapsed_integralNull hp hw hn (noncollapse_at_finite_time hp hw).1

example (hp : IsKahler p) (hw : IsForwardMaximal p w (ENNReal.ofReal T))
    (hr : HasModifications n X) (x : X) :
    x ∈ integralNull (p - T • ricciForm p hp) ↔ ∃ (m : ℕ) (V : Set X), 0 < m ∧
      IsIrreducibleAnalyticSubvariety (Fin n → ℂ) V ∧ (regularPart (n := n) m V).Nonempty ∧
      x ∈ V ∧ Tendsto (fun t ↦ regularIntegral m V (w t)) (𝓝[<] T) (𝓝 0) := by
  have ht := ENNReal.ofReal_pos.mp hw.1
  exact mem_integralNull_iff_vanishing hp (hw.2.1 _ ht le_rfl) ht
    (noncollapse_at_finite_time hp hw).1 hr x

assert_no_sorry KAWA.CT.collapsed_integralNull
assert_no_sorry KAWA.CT.tendsto_regularIntegral
assert_no_sorry KAWA.CT.mem_integralNull_iff_vanishing
assert_no_sorry KAWA.CT.integralNull_class
assert_no_sorry KAWA.CT.regular_equality_from_barrier
assert_no_sorry KAWA.CT.convergence_from_barrier
assert_no_sorry KAWA.CT.flow_on_regular_complement

end KAWA.CT
