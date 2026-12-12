module

public import LeanWorkspace.KAWA.NormalizedTrace
public import LeanWorkspace.KAWA.MetricEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # KAWA §5, comparison on the regular set in Theorem 5.3

The volume inequality holds everywhere, including on the pole set.
The two metric inequalities in (5.8) are uniform in time on each compact
subset disjoint from that set. No higher order estimate is assumed.
-/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {ε : ℝ} {u : X → ℝ} {K : Set X}

/-- The density comparison just before (5.8). The weight is the first
power of exp ψ, with value zero at a pole. -/
theorem normalized_volume_lower (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target →
        C⁻¹ * singularExp (ψ (e.val.symm z)) * (kahlerVolume w₀ h₀).density e z ≤
          (Nat.factorial n : ℝ) * (metricMatrix (w t) e z).det.re := by
  obtain ⟨A,_,ha⟩ := normalized_log_lower h₀ Ω hχ ψ hψ hneg hs hε hbar
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous.continuousOn
  refine ⟨Real.exp (A+B),Real.exp_pos _,?_⟩
  intro w hw t ht e z hz
  have hp := (hw (t+1) (by linarith only [ht])).2.2.choose t
    ⟨ht,lt_add_of_pos_right _ one_pos⟩
  rw [← kahlerVolume_apply hp e hz]
  have hp' := (kahlerVolume (w t) hp).positive e z hz
  have h₀' := (kahlerVolume w₀ h₀).positive e z hz
  have hΩ := Ω.positive e z hz
  rcases eq_or_ne (ψ (e.val.symm z)) ⊥ with hx|hx
  · rw [hx,singularExp_bot,mul_zero,zero_mul]
    exact hp'.le
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hx
  have h := ha w hw t ht (e.val.symm z)
  rw [← hr,WithBot.coe_le_coe,kahlerLog_eq hp Ω,volumeLogRatio_chart _ _ e hz,
    Real.log_div hp'.ne' hΩ.ne'] at h
  have hi := hB (e.val.symm z) (mem_univ _)
  rw [Real.norm_eq_abs,volumeLogRatio_chart _ _ e hz, Real.log_div h₀'.ne' hΩ.ne'] at hi
  have hinv := inv_pos.mpr (Real.exp_pos (A+B))
  rw [← hr,singularExp_coe,← Real.log_le_log_iff
    (mul_pos (mul_pos hinv (Real.exp_pos _)) h₀') hp',
    Real.log_mul (mul_pos hinv (Real.exp_pos r)).ne' h₀'.ne',
    Real.log_mul hinv.ne' (Real.exp_pos _).ne',Real.log_inv,Real.log_exp,Real.log_exp]
  linarith only [h,(abs_le.mp hi).2]

private theorem comparison_from_trace (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hu : Continuous u) (hK : IsCompact K) (hKU : K ⊆ {x | 0 < u x})
    (A D : ℝ) (hD : 0 < D)
    (ha : ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, 0 < u x → Real.log (u x) ≤ kahlerLog (w t) Ω x + A)
    (hd : ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, 0 < u x →
        metricTrace h₀ (w t) x ≤ D * Real.exp (-D * Real.log (u x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : Fin n → ℂ,
          C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  have hlog : ContinuousOn (fun x ↦ Real.log (u x)) K :=
    hu.continuousOn.log fun x hx ↦ (show 0 < u x from hKU hx).ne'
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hlog
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn
    (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous.continuousOn
  let M := D * Real.exp (D * B)
  let L := N + B + A
  let P := M ^ (n - 1) / ((n - 1).factorial : ℝ) * Real.exp L
  have hM : 0 < M := mul_pos hD (Real.exp_pos _)
  have hC : 0 < max M P := hM.trans_le (le_max_left _ _)
  refine ⟨max M P,hC,?_⟩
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
  have hp := (hw (t+1) (by linarith only [ht])).2.2.choose t
    ⟨ht,lt_add_of_pos_right _ one_pos⟩
  have htr : metricTrace h₀ (w t) x ≤ M := by
    refine (hd w hw t ht x hx').trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hD.le)
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hl hD.le
  have hvol : volumeLogRatio (kahlerVolume w₀ h₀) (kahlerVolume (w t) hp) x ≤ L := by
    have hi : volumeLogRatio (kahlerVolume w₀ h₀) Ω x ≤ N :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hN x hx)
    rw [volumeLogRatio_sub _ _ Ω, ← kahlerLog_eq hp Ω]
    unfold L
    linarith only [hi, ha w hw t ht x hx', hl]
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

/-- Equation (5.8) on any compact subset of the positive locus of the
continuous weight. Both estimates are independent of all times t ≥ 0. -/
theorem normalized_weight_metric_on_compact (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hK : IsCompact K) (hKU : K ⊆ {x | 0 < u x}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : Fin n → ℂ,
          C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  obtain ⟨A,_,ha⟩ := normalized_weight_log_lower h₀ Ω hχ hu hn hb hreg hε hbar
  obtain ⟨D,hD,hd⟩ := normalized_weight_trace h₀ Ω hχ hu hn hb hreg hε hbar
  exact comparison_from_trace h₀ Ω hu hK hKU A D hD ha hd

/-- Equation (5.8) for the original extended-real barrier. The same constant
works in all charts, including on the zero section of the tangent bundle. -/
theorem normalized_metric_on_compact (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z))
    (hK : IsCompact K) (hKU : K ⊆ {x | ψ x ≠ ⊥}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : Fin n → ℂ,
          C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  have hshift : w₀ + (1 : ℝ) • (χ - w₀) = χ := by rw [one_smul]; abel
  obtain ⟨hu,hn,hb,hreg,H⟩ := singular_weight_data (w₀ := w₀) (χ := χ - w₀) (T := 1)
    (ε := ε) ψ hψ hneg hs (by rw [hshift]; exact hbar)
  rw [hshift] at H
  exact normalized_weight_metric_on_compact h₀ Ω hχ hu hn hb hreg hε H hK
    (fun _ hx ↦ singularExp_pos_iff.mpr (hKU hx))

end KAWA
