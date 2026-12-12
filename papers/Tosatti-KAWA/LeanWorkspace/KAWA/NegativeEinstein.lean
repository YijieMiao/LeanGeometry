module

public import LeanWorkspace.KAWA.FirstChern
import LeanWorkspace.KAWA.MetricTrace
import LeanWorkspace.KAWA.DeterminantOrder
import Mathlib.Tactic.Abel

/-!
# KAWA Theorem 5.2, uniqueness of the negative Kähler–Einstein metric

The Ricci difference already supplies the potential as the logarithmic
volume ratio. At its maximum the form inequality gives a determinant
comparison. Applying it in both orders forces the ratio to be one.
-/

public section
namespace KAWA
open Set
open scoped ContDiff Manifold ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {w b : ↥(closedForms n X)}

private theorem negative_einstein_log_nonpos (hw : IsKahler w) (hb : IsKahler b)
    (ew : ricciForm w hw = -w) (eb : ricciForm b hb = -b) (x : X) :
    volumeLogRatio (kahlerVolume w hw) (kahlerVolume b hb) x ≤ 0 := by
  let φ := volumeLogRatio (kahlerVolume w hw) (kahlerVolume b hb)
  have he : w = b + ddC n X φ := by
    unfold φ
    rw [← ricciForm_sub, eb, ew]
    abel
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩
    φ.contMDiff.continuous.continuousOn
  let e : Chart n X := ⟨chartAt (Fin n → ℂ) p, chart_mem_atlas _ _⟩
  have hx : p ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hH := (complexLaplacian_maximum hb φ (hp.isLocalMax Filter.univ_mem)).1 e hx
  have hm : metricMatrix w e (e.val p) ≤ metricMatrix b e (e.val p) := by
    rw [he, metricMatrix_add]
    exact add_le_of_nonpos_right hH
  have hφ := kahlerVolume_log_ratio hw hb e hz
  rw [e.val.left_inv hx, Real.log_div (metricMatrix_det_pos hw e hz).ne'
    (metricMatrix_det_pos hb e hz).ne'] at hφ
  exact (hp (mem_univ x)).trans (hφ.trans_le
    (sub_nonpos.mpr (log_det_le_log_det (metricMatrix_posDef hw e hz) hm)))

/-- Uniqueness among all metrics with Ric(ω) = −ω. No cohomological
assumption or choice of initial metric is needed for uniqueness. -/
theorem negative_einstein_unique (hw : IsKahler w) (hb : IsKahler b)
    (ew : ricciForm w hw = -w) (eb : ricciForm b hb = -b) : w = b := by
  have hφ : volumeLogRatio (kahlerVolume w hw) (kahlerVolume b hb) = 0 := by
    refine ContMDiffMap.ext fun x ↦ le_antisymm (negative_einstein_log_nonpos hw hb ew eb x) ?_
    have h := negative_einstein_log_nonpos hb hw eb ew x
    let e : Chart n X := ⟨chartAt (Fin n → ℂ) x, chart_mem_atlas _ _⟩
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have hs : volumeLogRatio (kahlerVolume b hb) (kahlerVolume w hw) x =
        -volumeLogRatio (kahlerVolume w hw) (kahlerVolume b hb) x := by
      rw [← e.val.left_inv hx, kahlerVolume_log_ratio hb hw e hz,
        kahlerVolume_log_ratio hw hb e hz, ← inv_div, Real.log_inv]
    rw [hs] at h
    exact neg_nonpos.mp h
  have he := ricciForm_sub hb hw
  rw [eb, ew, hφ, map_zero] at he
  exact neg_injective (sub_eq_zero.mp he).symm

end KAWA
