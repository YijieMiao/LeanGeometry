module

public import LeanWorkspace.KAWA.TraceDet
public import LeanWorkspace.KAWA.MetricTrace
public import LeanWorkspace.KAWA.KahlerVolume

/-!
# The pointwise trace comparison on KAWA p. 41

The reference and moving metrics can be any two Kähler forms. The density
factor in each chart is n! det H, so n! cancels in the quotient. The distinct
factor (n − 1)! from the trace inequality remains in both statements.
-/

public section
namespace KAWA

open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ w : ↥(closedForms n X)}

/-- KAWA p. 41 in any admissible local frame. -/
theorem metricTrace_le_density_ratio (hn : 0 < n) (h₀ : IsKahler w₀) (hw : IsKahler w)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    metricTrace h₀ w (e.val.symm z) ≤
      (metricTrace hw w₀ (e.val.symm z)) ^ (n - 1) / ((n - 1).factorial : ℝ) *
      ((kahlerVolume w hw).density e z / (kahlerVolume w₀ h₀).density e z) := by
  rw [kahlerVolume_apply hw e hz, kahlerVolume_apply h₀ e hz,
    mul_div_mul_left _ _ (factorial_pos_real n).ne']
  have h := relative_trace_det n hn _ _ (metricMatrix_posDef h₀ e hz) (metricMatrix_posDef hw e hz)
  rw [← metricTrace_apply h₀ w e hz, ← metricTrace_apply hw w₀ e hz,
    ← metricMatrix_det_real hw e hz, ← metricMatrix_det_real h₀ e hz] at h
  apply (RCLike.ofReal_le_ofReal (K := ℂ)).mp
  simp only [RCLike.ofReal_mul, RCLike.ofReal_div, RCLike.ofReal_pow, RCLike.ofReal_natCast]
  exact h

/-- The global estimate with volume ratio ωⁿ/ω₀ⁿ. The metric in the
numerator of the volume ratio is the one being traced on the left. -/
theorem metricTrace_le_exp_log_ratio (hn : 0 < n) (h₀ : IsKahler w₀) (hw : IsKahler w)
    (x : X) :
    metricTrace h₀ w x ≤
      (metricTrace hw w₀ x) ^ (n - 1) / ((n - 1).factorial : ℝ) *
      Real.exp (volumeLogRatio (kahlerVolume w hw) (kahlerVolume w₀ h₀) x) := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hr := volumeLogRatio_chart (kahlerVolume w hw) (kahlerVolume w₀ h₀) e hz
  have ht := metricTrace_le_density_ratio hn h₀ hw e hz
  rw [e.val.left_inv hx] at hr ht
  rw [hr, Real.exp_log (div_pos ((kahlerVolume w hw).positive e _ hz)
    ((kahlerVolume w₀ h₀).positive e _ hz))]
  exact ht

end KAWA
