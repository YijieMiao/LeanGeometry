module

public import LeanWorkspace.KAWA.MetricDensity
public import LeanWorkspace.KAWA.Volume

/-! # The Kähler volume in holomorphic frames, including the factor n! -/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Total expression for integration. Only its values at positive metrics are used. -/
@[expose] noncomputable def kahlerLog (w : ↥(closedForms n X)) (Ω : PositiveVolume n X)
    (x : X) : ℝ :=
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  Real.log ((n.factorial : ℝ) * (metricMatrix w e (e.val x)).det.re / Ω.density e (e.val x))

theorem factorial_pos_real (n : ℕ) : 0 < (n.factorial : ℝ) := by
  exact_mod_cast n.factorial_pos

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [CompactSpace X] [T2Space X]
variable {w b : ↥(closedForms n X)}

/-- The standard determinant expression of the Kähler volume. -/
@[expose] noncomputable def kahlerVolume (w : ↥(closedForms n X)) (hw : IsKahler w) :
    PositiveVolume n X := by
  classical
  refine ⟨fun e z ↦ if z ∈ e.val.target then
    (n.factorial : ℝ) * (metricMatrix w e z).det.re else 0, ?_, ?_, ?_, ?_⟩
  · intro e z hz
    exact ite_eq_right hz
  · intro e z hz
    rw [ite_eq_left hz]
    exact mul_pos (factorial_pos_real n) (metricMatrix_det_pos hw e hz)
  · intro e z hz
    refine (contDiffAt_const (c := (n.factorial : ℝ)) |>.mul
      (metricMatrix_det_smooth hw e hz)).congr_of_eventuallyEq ?_
    exact (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ ite_eq_left hy
  · intro e f z hz hx
    rw [ite_eq_left hz, ite_eq_left (f.val.map_source hx), metricMatrix_det_change hw e f hz hx,
      mul_left_comm]
    rfl

theorem kahlerVolume_apply (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (kahlerVolume w hw).density e z = (n.factorial : ℝ) * (metricMatrix w e z).det.re := by
  simp only [kahlerVolume, ite_eq_left hz]

theorem kahlerLog_eq (hw : IsKahler w) (Ω : PositiveVolume n X) :
    kahlerLog w Ω = ⇑(volumeLogRatio (kahlerVolume w hw) Ω) := by
  funext x
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := volumeLogRatio_chart (kahlerVolume w hw) Ω e hz
  rw [e.val.left_inv hx, kahlerVolume_apply hw e hz] at h
  exact h.symm

theorem kahlerLog_chart (hw : IsKahler w) (Ω : PositiveVolume n X) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    kahlerLog w Ω (e.val.symm z) =
      Real.log ((n.factorial : ℝ) * (metricMatrix w e z).det.re / Ω.density e z) := by
  rw [kahlerLog_eq hw Ω, volumeLogRatio_chart _ _ e hz, kahlerVolume_apply hw e hz]

theorem kahlerVolume_log_ratio (hb : IsKahler b) (hw : IsKahler w) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    volumeLogRatio (kahlerVolume b hb) (kahlerVolume w hw) (e.val.symm z) =
      Real.log ((metricMatrix b e z).det.re / (metricMatrix w e z).det.re) := by
  rw [volumeLogRatio_chart _ _ e hz, kahlerVolume_apply hb e hz, kahlerVolume_apply hw e hz,
    mul_div_mul_left _ _ (factorial_pos_real n).ne']

end KAWA
