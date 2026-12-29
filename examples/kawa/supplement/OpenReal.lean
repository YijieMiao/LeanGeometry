module

public import OpenChart
public import IntrinsicOrderKahler
import all MetricClock

/-!
# Real first order covariant estimates on the open domain

All constants are taken on the compact chart piece before choosing a
lifespan, including when the flow starts with data just on this domain.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex Set RealChart
open scoped Manifold ContDiff ENNReal Matrix.Norms.Elementwise

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- Sum of the background Hilbert norms of the two-form and its associated
Riemannian tensor, with all real covariant derivatives through order k. -/
@[expose] def realJetSize (b g : ↥(closedForms n X)) (e : Chart n X) (k : ℕ) (z : V) : ℝ :=
  (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric b e z)
    (covariantJet (christoffel (chartMetric b e)) (chartForm g e) j z)) +
  (∑ j ∈ Finset.range (k+1), metricNorm (chartMetric b e z)
    (covariantJet (christoffel (chartMetric b e)) (bilinearTensor V ∘ chartMetric g e) j z))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {b : ↥(closedForms n X)}

theorem real_first_bound_on_chart (hb : IsKahler b)
    {U : Set X} (hU : IsOpen U) (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (τ : ℝ≥0∞)
      (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ z ∈ L,
        realJetSize b (w t) e 1 z ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → realJetSize b (w t) e 1 z ≤ C ε) := by
  obtain ⟨B,hB,H⟩ := exists_metric_inverse_bound hb e hL hs hN
  obtain ⟨A,_,hA⟩ := exists_kahler_chart_bound e.val.open_target hL hs b e
    (Subset.rfl) (fun z hz ↦ hb e z hz) 1
  let F := fun P : ℝ ↦ A * (B + ‖formMatrixMap (n := n)‖ * |P|)
  have hF (g : ↥(closedForms n X)) (z : V) (hz : z ∈ L) (P : ℝ)
      (hu : ‖metricMatrix g e z‖ ≤ B)
      (hp : ‖iteratedFDeriv ℝ 1 (g.val e) z‖ ≤ P) : realJetSize b g e 1 z ≤ F P := by
    apply hA g z hz _ (by positivity)
    intro i hi
    interval_cases i
    · rw [norm_iteratedFDeriv_zero]
      exact hu.trans (le_add_of_nonneg_right (by positivity))
    · rw [norm_iteratedFDeriv_one]
      exact (form_derivative_le g e (hs hz)).trans ((mul_le_mul_of_nonneg_left
        (hp.trans (le_abs_self _)) (norm_nonneg _)).trans (le_add_of_nonneg_left hB.le))
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_comparison hb hU e hL hs hin hN
  refine ⟨fun ε ↦ F (C ε),?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := hC a ha
  refine ⟨F M,?_⟩
  intro τ w hw hc t ht ht' z hz
  obtain ⟨T,htT,hT⟩ := KAWA.IsKahlerRicciFlowOn.finite_interval ht ht'
  have hg := (hw T (ht.trans_lt htT.2) hT).2.2.choose t htT
  have hu := (H _ hg z hz (hc t ht ht' e z (hs hz) (hin z hz))).1
  obtain ⟨h₀,hε⟩ := hM τ w hw hc t ht ht' z hz
  exact ⟨hF _ _ hz _ hu h₀,fun ε he he' ↦ hF _ _ hz _ hu (hε ε he he')⟩

end KAWA.OpenDomain
