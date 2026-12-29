module

import TimeApplication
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


example (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ (C D : ℕ → ℝ) (A : ℕ → ℕ → ℝ), (∀ k, 0 < C k) ∧ (∀ k, 0 < D k) ∧
      (∀ k j, 0 < A k j) ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
        let φ := flowPotential hw.1 hw.2.2.choose Ω
        ∃ ψ : ℕ → ℝ → FunR, ∀ t ∈ Ico 0 T,
          (∀ k, OpenDomain.formCKNorm b (w t) k univ ≤ D k) ∧
          (∀ k, scalarCKNorm b (φ t) k ≤ C k) ∧
          (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
            (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v]) ∧
          (∀ j, (∀ x, ψ j t x = iteratedDerivWithin j (fun s ↦ φ s x) (Ico 0 T) t) ∧
            ∀ k, scalarCKNorm b (ψ j t) k ≤ A k j) :=
  metric_and_potential_estimates hb hT hTS hB Ω hχ

example (hb : IsKahler b) (ha : IsKahler χ) :
    flowTime b = ⊤ ↔ flowTime χ = ⊤ := by
  rw [← exists_immortal_iff_flowTime_eq_top,← exists_immortal_iff_flowTime_eq_top]
  exact immortal_independent hb ha

example (hb : IsKahler b) :
    flowTime b = sSup (ENNReal.ofReal '' {t : ℝ | 0 < t ∧
      classOf n X b - (2 * Real.pi * t) • firstChernClass b hb ∈ kahlerCone n X}) :=
  flowTime_eq_classTime hb

assert_no_sorry KAWA.metric_and_potential_estimates
#print axioms KAWA.metric_and_potential_estimates
assert_no_sorry KAWA.immortal_independent
#print axioms KAWA.immortal_independent
assert_no_sorry KAWA.subcritical_mixed_bounds
#print axioms KAWA.subcritical_mixed_bounds
assert_no_sorry KAWA.mixed_bounds_of_time_gap
#print axioms KAWA.mixed_bounds_of_time_gap
assert_no_sorry KAWA.restrict_time_deriv
#print axioms KAWA.restrict_time_deriv

end KAWA
