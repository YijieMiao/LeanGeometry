module

public import LeanWorkspace.KAWA.SingularTrace
import Mathlib.Tactic.Linarith

/-! # Uniform comparison on compact subsets in the proof of Theorem 4.3

Only compactness and avoidance of the poles are required of K. We take
the lower bound on log u before introducing the flow. The volume ratio
relative to the initial metric uses the fixed initial logarithmic density.
-/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold Topology ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {T ε : ℝ} {u : X → ℝ} {K : Set X}

/-- Lemmas 4.10 and 4.11 give both metric bounds on every compact subset
of the regular locus. The same constant works for all the given solutions. -/
theorem singular_metric_on_compact (hT : 0 < T) (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hK : IsCompact K) (hKU : K ⊆ {x | 0 < u x}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : Fin n → ℂ,
          C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  obtain ⟨A,hA,ha⟩ := singular_speed_lower hT h₀ Ω hχ hu hn hb hreg hε hbar
  obtain ⟨D,hD,hd⟩ := singular_trace_bound hT h₀ Ω hχ hu hn hb hreg hε hbar
  have hlog : ContinuousOn (fun x ↦ Real.log (u x)) K :=
    hu.continuousOn.log fun x hx ↦ (show 0 < u x from hKU hx).ne'
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hlog
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn
    (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous.continuousOn
  let M := D * Real.exp (D * B)
  let L := N + A * B + A
  let P := M ^ (n - 1) / ((n - 1).factorial : ℝ) * Real.exp L
  have hM : 0 < M := mul_pos hD (Real.exp_pos _)
  have hC : 0 < max M P := hM.trans_le (le_max_left _ _)
  refine ⟨max M P, hC, ?_⟩
  intro w hw t ht e z hz hx v
  by_cases hv : v = 0
  · subst v
    have hzero (a : ↥(closedForms n X)) :
        a.val e z ![(0 : Fin n → ℂ), Complex.I • (0 : Fin n → ℂ)] = 0 :=
      (a.val e z).map_coord_zero (0 : Fin 2) rfl
    simp only [hzero, mul_zero, le_refl, and_self]
  have hdim : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    subst n
    exact hv (Subsingleton.elim _ _)
  let x := e.val.symm z
  have hx' : 0 < u x := hKU hx
  have hl : -Real.log (u x) ≤ B :=
    (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hB x hx)
  have hp := hw.2.2.choose t ht
  have htr : metricTrace h₀ (w t) x ≤ M := by
    refine ((hd w hw t ht x).2 hx').trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hD.le)
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hl hD.le
  have hvol : volumeLogRatio (kahlerVolume w₀ h₀) (kahlerVolume (w t) hp) x ≤ L := by
    have hi : volumeLogRatio (kahlerVolume w₀ h₀) Ω x ≤ N :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hN x hx)
    rw [volumeLogRatio_sub _ _ Ω, ← kahlerLog_eq hp Ω]
    unfold L
    linarith only [hi, ha w hw t ht x hx', mul_le_mul_of_nonneg_left hl hA.le]
  have hrev : metricTrace hp w₀ x ≤ P :=
    (metricTrace_le_exp_log_ratio hdim hp h₀ x).trans
      (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (metricTrace_nonneg h₀ hp x) htr _) (factorial_pos_real _).le)
        (Real.exp_le_exp.mpr hvol) (Real.exp_pos _).le
        (div_nonneg (pow_nonneg hM.le _) (factorial_pos_real _).le))
  constructor
  · rw [inv_mul_le_iff₀ hC]
    exact (metric_le_trace_mul hp h₀ e hz v).trans
      (mul_le_mul_of_nonneg_right (hrev.trans (le_max_right _ _)) (hp e z hz v hv).le)
  · exact (metric_le_trace_mul h₀ hp e hz v).trans
      (mul_le_mul_of_nonneg_right (htr.trans (le_max_left _ _)) (h₀ e z hz v hv).le)

end KAWA
