module

public import BiholoPullback
import Mathlib.Tactic.FinCases

/-! # Naturality of the Ricci form and transport of the Einstein equation -/

public section
noncomputable section
namespace KAWA
open Set Filter Matrix
open scoped ContDiff Topology Manifold
local notation "V(" m ")" => (Fin m → ℂ)
local notation "J(" m ")" => 𝓘(ℂ,V(m))
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace V(n) M] [IsManifold J(n) ω M]
  [TopologicalSpace N] [ChartedSpace V(n) N] [IsManifold J(n) ω N]
  (g : Diffeomorph J(n) J(n) M N ω)

theorem metricMatrix_det_biholoPull (b : ↥(closedForms n N)) (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    (metricMatrix (biholoPull g b) e z).det.re =
      Complex.normSq (LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap).det *
        (metricMatrix b f (f.val (g (e.val.symm z)))).det.re := by
  let L := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) z).toLinearMap
  have h : (metricMatrix (biholoPull g b) e z).det =
      (Complex.normSq L.det : ℂ) * (metricMatrix b f (f.val (g (e.val.symm z)))).det := by
    rw [metricMatrix_biholoPull g b e f hz hx,det_mul,det_mul,det_conjTranspose,
      Complex.star_def,Complex.normSq_eq_conj_mul_self]
    exact mul_right_comm _ _ _
  rw [h,Complex.re_ofReal_mul]

private theorem biholo_jac_smooth (e : Chart n M) (f : Chart n N)
    {z : V(n)} (hz : z ∈ e.val.target) (hx : g (e.val.symm z) ∈ f.val.source) :
    ContDiffAt ℂ ω (fun y ↦
      (LinearMap.toMatrix' (fderiv ℂ (f.val ∘ g ∘ e.val.symm) y).toLinearMap).det) z := by
  have hd := (biholo_coordinate_smooth g e f hz hx).fderiv_right (m := ω) (by simp)
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
  exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)

variable [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]

private theorem biholo_log_ddc {b : ↥(closedForms n N)} (hb : IsKahler b)
    (e : Chart n M) (f : Chart n N) {z : V(n)} (hz : z ∈ e.val.target)
    (hx : g (e.val.symm z) ∈ f.val.source) :
    localDDC (fun y ↦ Real.log (metricMatrix (biholoPull g b) e y).det.re) z =
    localDDC ((fun y ↦ Real.log (metricMatrix b f y).det.re) ∘ (f.val ∘ g ∘ e.val.symm)) z := by
  let F := f.val ∘ g ∘ e.val.symm
  let j := fun y ↦ (LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap).det
  have hj : ContDiffAt ℂ ω j z := biholo_jac_smooth g e f hz hx
  have hn : j z ≠ 0 := by
    have hp := (metricMatrix_det_pos (biholoPull_kahler g hb) e hz).ne'
    rw [metricMatrix_det_biholoPull g b e f hz hx] at hp
    have hs : Complex.normSq (j z) ≠ 0 := left_ne_zero_of_mul hp
    intro h
    exact hs (by rw [h,map_zero])
  have hf := metricMatrix_log_det_smooth hb f (f.val.map_source hx)
  have ht := ((biholo_coordinate_smooth g e f hz hx).of_le (m := ∞) (by simp)).restrict_scalars ℝ
  have he : (fun y ↦ Real.log (metricMatrix (biholoPull g b) e y).det.re) =ᶠ[𝓝 z]
      (fun y ↦ Real.log (Complex.normSq (j y))) +
        ((fun y ↦ Real.log (metricMatrix b f y).det.re) ∘ F) := by
    filter_upwards [biholo_coordinate_near g e f hz hx] with y hy
    have hp := (metricMatrix_det_pos (biholoPull_kahler g hb) e hy.1).ne'
    rw [metricMatrix_det_biholoPull g b e f hy.1 hy.2] at hp ⊢
    exact Real.log_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
  rw [localDDC_congr he]
  unfold localDDC
  rw [extDeriv_dC_add ((contDiffAt_log_normSq hj hn).of_le (by simp))
    ((hf.comp z ht).of_le (by simp)),extDeriv_dC_log_normSq_zero hj hn,zero_add]

/-- The Ricci form of the pulled back metric is the pullback of the Ricci form. -/
theorem biholoPull_ricci {b : ↥(closedForms n N)} (hb : IsKahler b) :
    ricciForm (biholoPull g b) (biholoPull_kahler g hb) = biholoPull g (ricciForm b hb) := by
  apply closedForm_ext
  intro e z hz
  let f : Chart n N := achart V(n) (g (e.val.symm z))
  have hx : g (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  have ht := (biholo_coordinate_smooth g e f hz hx).of_le (m := 2) (by simp)
  have hf := (metricMatrix_log_det_smooth hb f (f.val.map_source hx)).of_le (m := 2) (by simp)
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,biholoPull_eval g _ e f hz hx,ricciForm_apply _ _ hz,
    ricciForm_apply _ _ (f.val.map_source hx),biholo_log_ddc g hb e f hz hx]
  exact congrArg Neg.neg (extDeriv_dC_comp_complex hf ht _ _)

/-- The Einstein constant is unchanged under biholomorphic identification. -/
theorem biholoPull_einstein {b : ↥(closedForms n N)} (hb : IsKahler b)
    {r : ℝ} (h : ricciForm b hb = r • b) :
    ricciForm (biholoPull g b) (biholoPull_kahler g hb) = r • biholoPull g b := by
  rw [biholoPull_ricci g hb,h,biholoPull_smul]

end KAWA
