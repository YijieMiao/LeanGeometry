module

public import SphereDensity
import Mathlib.Tactic.Linarith

/-! # Constant curvature forms on complex curves, KAWA Examples 3.12 and 3.14 -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

local notation "V" => (Fin 1 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms 1 X)} {w : ℝ → ↥(closedForms 1 X)}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8


/-- In unit spherical or disc coordinates the form is recovered from its density. -/
theorem curve_space_form (c : ℝ) (hc : c ^ 2 = 1) (Ω : PositiveVolume 1 X)
    (hr : ∀ (e : Chart 1 X) z, z ∈ e.val.target → 0 < 1 + c * ‖z 0‖ ^ 2)
    (hd : ∀ (e : Chart 1 X) z, z ∈ e.val.target →
      Ω.density e z = (1 + c * ‖z 0‖ ^ 2)⁻¹ ^ 2) :
    let g := (c / 2) • ricciVolume Ω
    (∀ (e : Chart 1 X) z, z ∈ e.val.target →
      g.val e z = c • localDDC (fun y : V ↦ Real.log (1 + c * ‖y 0‖ ^ 2)) z) ∧
    (∀ (e : Chart 1 X) z, z ∈ e.val.target → metricMatrix g e z 0 0 = (Ω.density e z : ℂ)) ∧
    ∃ hg : IsKahler g, kahlerVolume g hg = Ω ∧ ricciForm g hg = (2 * c) • g := by
  intro g
  let f := fun y : V ↦ Real.log (1 + c * ‖y 0‖ ^ 2)
  have he (e : Chart 1 X) (z : V) (hz : z ∈ e.val.target) :
      g.val e z = c • localDDC f z := by
    have heq : Real.log ∘ Ω.density e =ᶠ[𝓝 z] (-2 : ℝ) • f := by
      filter_upwards [e.val.open_target.eventually_mem hz] with y hy
      simp only [Function.comp_apply,hd e y hy,Real.log_pow,Real.log_inv,Pi.smul_apply,
        smul_eq_mul,f]
      push_cast
      ring
    change (c / 2) • (ricciVolume Ω).val e z = _
    rw [ricciVolume_apply Ω e hz,localDDC_congr heq,localDDC,extDeriv_dC_smul,
      ← neg_smul,smul_smul]
    congr 1
    ring
  have hm (e : Chart 1 X) (z : V) (hz : z ∈ e.val.target) :
      metricMatrix g e z 0 0 = (Ω.density e z : ℂ) := by
    have hf : ContDiffAt ℝ 2 f z :=
      (contDiffAt_const.add (contDiffAt_const.mul ((curve_norm_sq_smooth z).of_le
        (by simp)))).log (hr e z hz).ne'
    have hm : metricMatrix g e z = c • leviMatrix (fderiv ℝ (fderiv ℝ f) z) := by
      refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
      rw [he e z hz,ContinuousAlternatingMap.smul_apply,extDeriv_dC_eq hf,
        Matrix.smul_mulVec,dotProduct_smul,Complex.smul_im,dotProduct_leviMatrix]
      simp only [smul_eq_mul]
      ring
    rw [hm,Matrix.smul_apply,Complex.real_smul,hd e z hz]
    unfold f
    rw [curve_levi c z (hr e z hz),← Complex.ofReal_mul,← mul_assoc,← sq,hc,one_mul]
  have hg : IsKahler g := by
    intro e z hz v hv
    have hv0 : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact h
    rw [metricMatrix_eval g e hz]
    simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_one,Pi.star_apply,Pi.smul_apply,smul_eq_mul,
      hm e z hz]
    rw [show star (v 0) * ((Ω.density e z : ℂ) * (Complex.I * v 0)) =
        ((Ω.density e z : ℂ) * (star (v 0) * v 0)) * Complex.I by ring,
      Complex.star_def,Complex.conj_mul',Complex.mul_I_im,← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_pos (by norm_num) (mul_pos (Ω.positive e z hz) (sq_pos_of_pos (norm_pos_iff.mpr hv0)))
  have hΩ : kahlerVolume g hg = Ω := by
    apply volume_ext
    intro e z hz
    rw [kahlerVolume_apply hg e hz,Matrix.det_fin_one,hm e z hz]
    simp
  refine ⟨he,hm,hg,hΩ,?_⟩
  rw [ricciForm,hΩ]
  unfold g
  rw [smul_smul,show 2 * c * (c / 2) = 1 by nlinarith,one_smul]

end KAWA
