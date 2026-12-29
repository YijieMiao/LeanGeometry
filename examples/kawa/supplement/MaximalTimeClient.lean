import MaximalTime
import Mathlib.Util.AssertNoSorry


noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


example (hb : IsKahler b) :
    let τ := sSup (ENNReal.ofReal '' {s : ℝ | 0 < s ∧
      classOf n X b - (2 * Real.pi * s) • firstChernClass b hb ∈ kahlerCone n X})
    0 < τ ∧ flowTime b = τ ∧
      ∃ w : ℝ → ↥(closedForms n X), w 0 = b ∧ IsForwardMaximal b w τ ∧
        (∀ (σ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn b v σ →
          σ ≤ τ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < σ}) ∧
        (∀ (σ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsForwardMaximal b v σ →
          σ = τ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}) :=
  maximal_existence_time hb

example (g₀ : KahlerMetric n X) :
    let τ := classTime n X g₀.val (firstChernClass g₀.val g₀.property)
    0 < τ ∧ ∃! g : ↥{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ} → KahlerMetric n X,
      ∃ w : ℝ → ↥(closedForms n X), (0 < τ ∧
        (∀ S : ℝ, 0 < S → ENNReal.ofReal S ≤ τ → IsKahlerRicciFlow g₀.val w S) ∧
        ¬ ∃ (σ : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), τ < σ ∧
          IsKahlerRicciFlowOn g₀.val v σ ∧ EqOn v w {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ}) ∧
        ∀ t, w t.val = (g t).val :=
  unique_maximal_flow g₀

example (hb : IsKahler b) :
    (∃ w, IsKahlerRicciFlowOn b w ⊤) ↔ IsNef n X (-firstChernClass b hb) :=
  immortal_iff_nef hb

assert_no_sorry KAWA.classTime_le_flowTime
#print axioms KAWA.classTime_le_flowTime
assert_no_sorry KAWA.flowTime_eq_classTime
#print axioms KAWA.flowTime_eq_classTime
assert_no_sorry KAWA.maximal_existence_time
#print axioms KAWA.maximal_existence_time
assert_no_sorry KAWA.unique_maximal_flow
#print axioms KAWA.unique_maximal_flow
assert_no_sorry KAWA.immortal_iff_nef
#print axioms KAWA.immortal_iff_nef

end KAWA
