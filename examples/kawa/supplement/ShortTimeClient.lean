module

import ShortTime
import Mathlib.Util.AssertNoSorry

/-!
# Independent call to KAWA Theorem 3.5

Only the initial metric and the standing assumptions on the compact
complex manifold enter the call. The second test opens the defining
predicate and checks the geometric differential equation on [0,ε).
-/

namespace KAWA
open Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

assert_no_sorry short_time_existence
#print axioms short_time_existence

example (g₀ : KahlerMetric n X) :
    ∃ ε : ℝ, ∃ hε : 0 < ε,
      ∃! w : ↥(Ico (0 : ℝ) ε) → KahlerMetric n X, SolvesKRF hε g₀ w :=
  short_time_existence g₀

example (ω₀ : KahlerMetric n X) :
    ∃ T : ℝ, 0 < T ∧ ∃! w : ↥(Ico (0 : ℝ) T) → KahlerMetric n X,
      ∃ g : ℝ → ↥(closedForms n X),
        (∀ t (ht : t ∈ Ico (0 : ℝ) T), g t = (w ⟨t,ht⟩).val) ∧
        SmoothMetricFamily g T ∧ g 0 = ω₀.val ∧
        ∃ hp : ∀ t ∈ Ico (0 : ℝ) T, IsKahler (g t),
          ∀ t (ht : t ∈ Ico 0 T), ∀ (e : Chart n X) z, z ∈ e.val.target →
            HasDerivWithinAt (fun s => (g s).val e z)
              (-(ricciForm (g t) (hp t ht)).val e z) (Ico 0 T) t := by
  obtain ⟨T,hT,h⟩ := short_time_existence ω₀
  exact ⟨T,hT,h⟩

end KAWA
