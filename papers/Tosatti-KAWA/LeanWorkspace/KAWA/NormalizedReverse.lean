module

public import LeanWorkspace.KAWA.MetricTraceDet
public import LeanWorkspace.KAWA.MetricTracePositive
public import LeanWorkspace.KAWA.NormalizedSpeed
import Mathlib.Tactic.Linarith

/-! # Reverse trace control for KAWA (5.7)

Scale the metric by 1/q before applying the trace–density comparison.
Both bounds are then independent of the time and of the positive scale q.
-/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ b : ↥(closedForms n X)}

/-- Scaling the metric against which we take the trace scales its inverse. -/
theorem metricTrace_smul_metric (hb : IsKahler b) {q : ℝ} (hq : 0 < q)
    (a : ↥(closedForms n X)) (x : X) :
    metricTrace (hb.smul hq) a x = q⁻¹ * metricTrace hb a x := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hinv : (q • metricMatrix b e (e.val x))⁻¹ = q⁻¹ • (metricMatrix b e (e.val x))⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hq.ne',
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hb e hz).det_pos.ne')]
  apply Complex.ofReal_injective
  rw [← e.val.left_inv hx, Complex.ofReal_mul, metricTrace_apply _ _ e hz,
    metricTrace_apply _ _ e hz, metricMatrix_smul, hinv, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul]

/-- Pointwise estimate for any positive scaling, with a constant chosen
before the moving metric, scale and point. -/
theorem normalized_reverse_trace (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (B R : ℝ)
    (hR : 0 < R) (hn : 0 < n) :
    ∃ P : ℝ, 0 < P ∧ ∀ (b : ↥(closedForms n X)) (hb : IsKahler b) (q : ℝ),
      0 < q → ∀ x : X, q * metricTrace hb w₀ x ≤ R →
      kahlerLog b Ω x - n * Real.log q ≤ B →
      Real.log (metricTrace h₀ b x) - Real.log q ≤ P := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨N,hN⟩ := isCompact_univ.exists_bound_of_continuousOn
    (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous.continuousOn
  let P := R ^ (n - 1) / ((n - 1).factorial : ℝ) * Real.exp (B + N)
  have hP : 0 < P := mul_pos (div_pos (pow_pos hR _) (factorial_pos_real _)) (Real.exp_pos _)
  refine ⟨P, hP, ?_⟩
  intro b hb q hq x hr hv
  have hp := hb.smul (inv_pos.mpr hq)
  have htr : metricTrace hp w₀ x ≤ R := by
    rw [metricTrace_smul_metric hb (inv_pos.mpr hq), inv_inv]
    exact hr
  have hvol : volumeLogRatio (kahlerVolume (q⁻¹ • b) hp) (kahlerVolume w₀ h₀) x ≤ B + N := by
    have hi : -volumeLogRatio (kahlerVolume w₀ h₀) Ω x ≤ N :=
      (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hN x (mem_univ _))
    rw [volumeLogRatio_sub _ _ Ω, ← kahlerLog_eq hp Ω, kahlerLog_smul hb (inv_pos.mpr hq),
      Real.log_inv]
    linarith only [hi,hv]
  have he : metricTrace h₀ (q⁻¹ • b) x = metricTrace h₀ b x / q := by
    rw [map_smul,div_eq_inv_mul]
    rfl
  rw [← Real.log_div (metricTrace_pos h₀ hb x).ne' hq.ne', ← he]
  refine (Real.log_le_self (metricTrace_nonneg h₀ hp x)).trans ?_
  exact (metricTrace_le_exp_log_ratio hn h₀ hp x).trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (metricTrace_nonneg hp h₀ x) htr _) (factorial_pos_real _).le)
      (Real.exp_le_exp.mpr hvol) (Real.exp_pos _).le
      (div_nonneg (pow_nonneg hR.le _) (factorial_pos_real _).le))

/-- Equations (5.4) and (5.5) bound the logarithmic volume ratio uniformly
over the whole half-line, including its initial time. -/
theorem normalized_log_upper (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, kahlerLog (w t) Ω x ≤ B := by
  obtain ⟨A,hA,ha⟩ := normalized_potential_upper w₀ χ Ω h₀
  obtain ⟨C,hC,hc⟩ := normalized_speed_upper h₀ Ω hχ
  refine ⟨A+C, add_pos hA hC, ?_⟩
  intro w hw t ht x
  obtain ⟨φ,h0,h⟩ := (normalized_iff_potential Ω hχ).mp hw
  have hT := ht.trans_lt (lt_add_one t)
  have htT : t ∈ Ico (0 : ℝ) (t+1) := ⟨ht,lt_add_one t⟩
  have hd := hc w φ h0 h _ hT t htT x
  rw [(((h _ hT).2 _ htT).2.2 x).derivWithin (uniqueDiffOn_Ico _ _ t htT)] at hd
  have he : C * (1+t) * Real.exp (-t) ≤ C := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), add_comm 1 t]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hC.le
  linarith only [ha w φ h0 h t ht x, hd, he]

end KAWA
