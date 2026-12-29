module

public import LeanGeometry.Geometry.Kahler.ChernSymmetry
public import LeanGeometry.Geometry.Kahler.MetricConjugate
import LeanGeometry.Geometry.Kahler.LoweredCurvature

/-! # The mixed diagonal identity for arbitrary closed real (1,1) forms -/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff Manifold

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

private theorem hol_derivative_congr {f g : (Fin n → ℂ) → ℂ} {x}
    (h : f =ᶠ[𝓝 x] g) (v : Fin n → ℂ) :
    wirtinger f x v = wirtinger g x v := by
  rw [wirtinger, wirtinger, h.fderiv_eq (𝕜 := ℝ)]

/-- Closedness exchanges the two diagonal directions of a mixed derivative.
The entries are those of the local Hermitian coefficient matrix, with no
positivity assumption on the form. -/
theorem swap_levi_entries (a : ↥(closedForms n X)) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) (i j : Fin n) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y i i).re)) z) j j =
      leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y j j).re)) z) i i := by
  have hr (k : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (metricMatrix a e y k k).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z
      ((metricMatrix_entry_smooth a e hz k k).of_le (by simp))
  have hd (k : Fin n) (y : Fin n → ℂ) (hy : y ∈ e.val.target) :
      (fun t ↦ ((metricMatrix a e t k k).re : ℂ)) =ᶠ[𝓝 y] (fun t ↦ metricMatrix a e t k k) := by
    filter_upwards [e.val.open_target.mem_nhds hy] with t ht
    refine Complex.ext (ofReal_re _) ?_
    rw [ofReal_im]
    exact (Complex.conj_eq_iff_im.mp ((metricMatrix_isHermitian a e ht).apply k k)).symm
  rw [leviMatrix_eq_wirtingerBar_wirtinger (hr i), leviMatrix_eq_wirtinger_wirtingerBar (hr j)]
  refine Eq.trans ?_ ((wirtingerBar_wirtinger_comm
    ((metricMatrix_entry_smooth a e hz i j).of_le (by simp)) (Pi.single j 1) (Pi.single i 1)).trans ?_)
  · apply wirtingerBar_congr
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    have hs := (metricMatrix_smooth a e hy).differentiableAt (by simp)
    rw [hol_derivative_congr (hd i y hy), wirtinger_apply hs, wirtinger_apply hs]
    exact metricMatrix_wirtinger_symm a e hy j i i
  · apply hol_derivative_congr
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    have hs := (metricMatrix_smooth a e hy).differentiableAt (by simp)
    rw [wirtingerBar_congr (hd j y hy), wirtingerBar_apply hs, wirtingerBar_apply hs,
      metricMatrix_wirtingerBar a e hy, metricMatrix_wirtingerBar a e hy,
      conjTranspose_apply, conjTranspose_apply, metricMatrix_wirtinger_symm a e hy j i j]
end

/-- The identity in complex dimension two used on the product in Example 3.15. -/
theorem swap_diagonal_levi {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 2 → ℂ) X]
    (a : ↥(closedForms 2 X)) (e : Chart 2 X) {z : Fin 2 → ℂ} (hz : z ∈ e.val.target) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y 0 0).re)) z) 1 1 =
      leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (metricMatrix a e y 1 1).re)) z) 0 0 :=
  swap_levi_entries a e hz 0 1

end KAWA
