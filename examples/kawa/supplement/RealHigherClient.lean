module

public import RealHigher
import Mathlib.Util.AssertNoSorry

/-!
# Real higher derivative clients

The final call tests that, once the coordinate estimate is supplied,
the delayed constant may be chosen before all initial forms, flows and
lifespans. The two comparison inequalities are retained on the open set.
-/

namespace KAWA.OpenDomain.HigherTests
open Complex Set KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff Manifold ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

assert_no_sorry KAWA.OpenDomain.intrinsic_higher_on_ball
#print axioms KAWA.OpenDomain.intrinsic_higher_on_ball
assert_no_sorry KAWA.OpenDomain.intrinsic_higher_of_coordinate_jets
#print axioms KAWA.OpenDomain.intrinsic_higher_of_coordinate_jets
assert_no_sorry KAWA.OpenDomain.intrinsic_higher_of_positive_coordinates
#print axioms KAWA.OpenDomain.intrinsic_higher_of_positive_coordinates

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℝ ι

example (q : ℕ) (hb : IsKahler b) (j : Chart n X) (L : E ≃L[ℝ] V)
    (p : E) {s : ℝ} (hs : MapsTo L (Metric.closedBall p s) j.val.target) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ g : ↥(closedForms n X), ∀ y ∈ Metric.closedBall p s,
      ∀ B : ℝ, (∀ i ≤ q, ‖iteratedFDeriv ℝ i (metricMatrix g j ∘ L) y‖ ≤ B) →
      intrinsicSize b g q (j.val.symm (L y)) ≤ J * B :=
  intrinsic_higher_on_ball q hb j L p hs

variable {Ω K : Set X} {M : ℝ}

example (q : ℕ) (hb : IsKahler b) (ho : IsOpen Ω) (hk : IsCompact K) (hi : K ⊆ Ω)
    (hM : 0 < M) (L : E ≃L[ℝ] V)
    (hd : ∀ (j : Chart n X) (o : E) {ρ R : ℝ}, 0 < ρ → ρ < R →
      MapsTo L (Metric.closedBall o R) j.val.target →
      (∀ y ∈ Metric.closedBall o R, j.val.symm (L y) ∈ Ω) →
      ∃ D : ℝ → ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∃ B : ℝ,
      ∀ (T : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn g v T →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ (j : Chart n X) y, y ∈ j.val.target →
        j.val.symm y ∈ Ω → ∀ u : V,
          M⁻¹ * b.val j y ![u,I • u] ≤ (v s).val j y ![u,I • u] ∧
          (v s).val j y ![u,I • u] ≤ M * b.val j y ![u,I • u]) →
      ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ y ∈ Metric.closedBall o ρ, ∀ i ≤ q,
        ‖iteratedFDeriv ℝ i (metricMatrix (v s) j ∘ L) y‖ ≤ B ∧
        (∀ d : ℝ, 0 < d → d ≤ s →
          ‖iteratedFDeriv ℝ i (metricMatrix (v s) j ∘ L) y‖ ≤ D d)) :
    ∃ D : ℝ → ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∃ B : ℝ,
      ∀ (T : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn g v T →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ (j : Chart n X) y, y ∈ j.val.target →
        j.val.symm y ∈ Ω → ∀ u : V,
          M⁻¹ * b.val j y ![u,I • u] ≤ (v s).val j y ![u,I • u] ∧
          (v s).val j y ![u,I • u] ≤ M * b.val j y ![u,I • u]) →
      ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ p ∈ K,
        intrinsicSize b (v s) q p ≤ B ∧
        (∀ d : ℝ, 0 < d → d ≤ s → intrinsicSize b (v s) q p ≤ D d) :=
  intrinsic_higher_of_coordinate_jets q hb ho hk hi hM L hd

example (q : ℕ) (hb : IsKahler b) (ho : IsOpen Ω) (hk : IsCompact K) (hi : K ⊆ Ω)
    (hM : 0 < M)
    (hd : n ≠ 0 → ∀ m : ℕ, 0 < m → ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
      (j : Chart n X) (o : EuclideanSpace ℝ (Fin m)) {ρ R : ℝ}, 0 < ρ → ρ < R →
      MapsTo L (Metric.closedBall o R) j.val.target →
      (∀ y ∈ Metric.closedBall o R, j.val.symm (L y) ∈ Ω) →
      ∃ D : ℝ → ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∃ B : ℝ,
      ∀ (T : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn g v T →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ (j : Chart n X) y, y ∈ j.val.target →
        j.val.symm y ∈ Ω → ∀ u : V,
          M⁻¹ * b.val j y ![u,I • u] ≤ (v s).val j y ![u,I • u] ∧
          (v s).val j y ![u,I • u] ≤ M * b.val j y ![u,I • u]) →
      ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ y ∈ Metric.closedBall o ρ, ∀ i ≤ q,
        ‖iteratedFDeriv ℝ i (metricMatrix (v s) j ∘ L) y‖ ≤ B ∧
        (∀ d : ℝ, 0 < d → d ≤ s →
          ‖iteratedFDeriv ℝ i (metricMatrix (v s) j ∘ L) y‖ ≤ D d)) :
    ∃ D : ℝ → ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∃ B : ℝ,
      ∀ (T : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn g v T →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ (j : Chart n X) y, y ∈ j.val.target →
        j.val.symm y ∈ Ω → ∀ u : V,
          M⁻¹ * b.val j y ![u,I • u] ≤ (v s).val j y ![u,I • u] ∧
          (v s).val j y ![u,I • u] ≤ M * b.val j y ![u,I • u]) →
      ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ p ∈ K,
        intrinsicSize b (v s) q p ≤ B ∧
        (∀ d : ℝ, 0 < d → d ≤ s → intrinsicSize b (v s) q p ≤ D d) :=
  intrinsic_higher_of_positive_coordinates q hb ho hk hi hM hd

example (q : ℕ) (hb : IsKahler b) (ho : IsOpen Ω) (hk : IsCompact K) (hi : K ⊆ Ω)
    (hM : 0 < M) (L : E ≃L[ℝ] V)
    (hd : ∀ (j : Chart n X) (o : E) {ρ R : ℝ}, 0 < ρ → ρ < R →
      MapsTo L (Metric.closedBall o R) j.val.target →
      (∀ y ∈ Metric.closedBall o R, j.val.symm (L y) ∈ Ω) →
      ∃ D : ℝ → ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∃ B : ℝ,
      ∀ (T : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn g v T →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ (j : Chart n X) y, y ∈ j.val.target →
        j.val.symm y ∈ Ω → ∀ u : V,
          M⁻¹ * b.val j y ![u,I • u] ≤ (v s).val j y ![u,I • u] ∧
          (v s).val j y ![u,I • u] ≤ M * b.val j y ![u,I • u]) →
      ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ y ∈ Metric.closedBall o ρ, ∀ i ≤ q,
        ‖iteratedFDeriv ℝ i (metricMatrix (v s) j ∘ L) y‖ ≤ B ∧
        (∀ d : ℝ, 0 < d → d ≤ s →
          ‖iteratedFDeriv ℝ i (metricMatrix (v s) j ∘ L) y‖ ≤ D d))
    {d : ℝ} (hd₀ : 0 < d) :
    ∃ C : ℝ, ∀ g : ↥(closedForms n X), IsKahler g →
      ∀ (T : ℝ≥0∞) (v : ℝ → ↥(closedForms n X)),
      (∀ S : ℝ, 0 < S → ENNReal.ofReal S ≤ T →
        SmoothMetricFamily v S ∧ v 0 = g ∧
        ∃ hp : ∀ s ∈ Ico (0 : ℝ) S, IsKahler (v s),
          ∀ s (hs : s ∈ Ico (0 : ℝ) S) (j : Chart n X) y, y ∈ j.val.target →
            HasDerivWithinAt (fun r => (v r).val j y)
              (-(ricciForm (v s) (hp s hs)).val j y) (Ico (0 : ℝ) S) s) →
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < T → ∀ (j : Chart n X) y, y ∈ j.val.target →
        j.val.symm y ∈ Ω → ∀ u : V,
          M⁻¹ * b.val j y ![u,I • u] ≤ (v s).val j y ![u,I • u] ∧
          (v s).val j y ![u,I • u] ≤ M * b.val j y ![u,I • u]) →
      ∀ s : ℝ, d ≤ s → ENNReal.ofReal s < T → ∀ p ∈ K,
        intrinsicSize b (v s) q p ≤ C := by
  obtain ⟨D,hD⟩ := intrinsic_higher_of_coordinate_jets q hb ho hk hi hM L hd
  refine ⟨D d,?_⟩
  intro g hg T v hv hc s hs ht p hp
  obtain ⟨_,h⟩ := hD g hg
  exact (h T v hv hc s (hd₀.le.trans hs) ht p hp).2 d hd₀ hs

end KAWA.OpenDomain.HigherTests
