module

public import LeanWorkspace.KAWA.FirstChern
import LeanWorkspace.KAWA.MetricTrace
import LeanWorkspace.KAWA.Pluriharmonic

/-! # Positive constant rescalings of a Kähler metric in KAWA §5.1 -/

public section
namespace KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] {w : ↥(closedForms n X)}

/-- The volume is multiplied by aⁿ, including in dimension zero. -/
theorem kahlerVolume_log_ratio_smul (hw : IsKahler w) {a : ℝ} (ha : 0 < a) (x : X) :
    volumeLogRatio (kahlerVolume (a • w) (hw.smul ha)) (kahlerVolume w hw) x =
      (n : ℝ) * Real.log a := by
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := kahlerVolume_log_ratio (hw.smul ha) hw e hz
  rw [e.val.left_inv hx, metricMatrix_smul, Matrix.det_smul_of_tower, Fintype.card_fin,
    Complex.smul_re, smul_eq_mul, mul_div_cancel_right₀ _ (metricMatrix_det_pos hw e hz).ne',
    Real.log_pow] at h
  exact h

/-- The Ricci form is unchanged by a positive scalar constant in space. -/
theorem ricciForm_smul (hw : IsKahler w) {a : ℝ} (ha : 0 < a) :
    ricciForm (a • w) (hw.smul ha) = ricciForm w hw := by
  symm
  rw [← sub_eq_zero, ricciForm_sub]
  apply ddC_zero_of_locally_constant
  exact fun x ↦ Filter.Eventually.of_forall fun y ↦
    (kahlerVolume_log_ratio_smul hw ha y).trans (kahlerVolume_log_ratio_smul hw ha x).symm

end KAWA
