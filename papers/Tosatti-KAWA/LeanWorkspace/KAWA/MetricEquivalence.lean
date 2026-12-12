module

public import LeanWorkspace.KAWA.MetricTraceDet
public import LeanWorkspace.KAWA.UniformEstimates
public import LeanWorkspace.KAWA.MetricOrder
import Mathlib.Tactic.Linarith

/-!
# KAWA Corollary 3.10. Derivation from the trace estimate of Theorem 3.9

There is no extra volume hypothesis. The reverse trace is bounded using
the determinant inequality and the speed estimate, including at t=0.
-/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}


omit [T2Space X] [CompactSpace X] in
theorem volumeLogRatio_sub (A B Ω : PositiveVolume n X) (x : X) :
    volumeLogRatio A B x = volumeLogRatio A Ω x - volumeLogRatio B Ω x := by
  change logDensityDiff A B x = logDensityDiff A Ω x - logDensityDiff B Ω x
  unfold logDensityDiff
  dsimp only
  abel

theorem reverse_trace_bound (hn : 0 < n) {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (h₀ : IsKahler w₀) (M : ℝ) :
    ∃ D : ℝ, ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ x : X, metricTrace h₀ (w t) x ≤ M) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x : X, metricTrace (hw.2.2.choose t ht) w₀ x ≤ D := by
  obtain ⟨B, _, hb⟩ := flow_speed_bound hT hTS hB Ω hχ
  refine ⟨M ^ (n-1) / ((n-1).factorial : ℝ) * Real.exp (2*B), ?_⟩
  intro w hw htr t ht x
  have hp := hw.2.2.choose t ht
  have hi := hb w hw 0 ⟨le_rfl, hT⟩ x
  rw [hw.2.1] at hi
  have hlog : volumeLogRatio (kahlerVolume w₀ h₀) (kahlerVolume (w t) hp) x ≤ 2*B := by
    rw [volumeLogRatio_sub _ _ Ω, ← kahlerLog_eq h₀ Ω, ← kahlerLog_eq hp Ω]
    linarith only [(abs_le.mp hi).2, (abs_le.mp (hb w hw t ht x)).1]
  have hpos := metricTrace_nonneg h₀ hp x
  exact (metricTrace_le_exp_log_ratio hn hp h₀ x).trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos (htr t ht x) _)
        (factorial_pos_real _).le) (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (hpos.trans (htr t ht x)) _) (factorial_pos_real _).le))

theorem uniform_metric_comparison_of_trace (hn : 0 < n) {S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (h₀ : IsKahler w₀) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      (∀ t ∈ Ico 0 T, ∀ x : X, metricTrace h₀ (w t) x ≤ M) →
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
        C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
        (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  obtain ⟨D,hD⟩ := reverse_trace_bound hn hT hTS hB Ω hχ h₀ M
  have hC : 0 < max M D := hM.trans_le (le_max_left _ _)
  refine ⟨max M D, hC, ?_⟩
  intro w hw htr t ht e z hz v
  by_cases hv : v = 0
  · subst v
    have hzero (a : ↥(closedForms n X)) : a.val e z ![(0 : V(n)), Complex.I • (0 : V(n))] = 0 :=
      (a.val e z).map_coord_zero (0 : Fin 2) rfl
    simp only [hzero, mul_zero, le_refl, and_self]
  have hp := hw.2.2.choose t ht
  constructor
  · rw [inv_mul_le_iff₀ hC]
    exact (metric_le_trace_mul hp h₀ e hz v).trans (mul_le_mul_of_nonneg_right
      ((hD w hw htr t ht _).trans (le_max_right _ _)) (hp e z hz v hv).le)
  · exact (metric_le_trace_mul h₀ hp e hz v).trans (mul_le_mul_of_nonneg_right
      ((htr t ht _).trans (le_max_left _ _)) (h₀ e z hz v hv).le)

end KAWA
