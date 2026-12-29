module

public import SectionSurfaceMass
public import SectionSurfaceTransition
public import SectionBlowup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! # Strict positivity of the plane pullback on every regular patch off E -/

public section
noncomputable section
namespace KAWA.Ruled
open Matrix Set Filter MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "L" => ((2 * Real.pi)⁻¹ • ambientForm)


theorem normalized_ambient_positive (f : Chart 2 Surface) {z : V} (hz : z ∈ f.val.target)
    (hx : f.val.symm z ∉ range exceptional) : (metricMatrix L f z).PosDef := by
  have ha : (metricMatrix ambientForm f z).PosDef := by
    obtain ⟨i,j,rfl⟩ := chart_cases f
    rw [metricMatrix_ambientForm]
    cases j
    · rw [range_exceptional,mem_preimage,mem_singleton_iff,exceptional_iff] at hx
      refine posDef_two_of_det
        (isHermitian_leviMatrix ((log_ambientD_smooth false z).of_le (by simp))) ?_ ?_
      · rw [ambientM_11,Complex.pos_iff,Complex.ofReal_re,Complex.ofReal_im]
        exact ⟨div_pos (baseD_pos z) (pow_pos (ambientD_pos _ z) 2),rfl⟩
      · rw [ambientM_det,Complex.pos_iff,Complex.ofReal_re,Complex.ofReal_im]
        exact ⟨div_pos (pow_pos (norm_pos_iff.mpr hx) _) (pow_pos (ambientD_pos _ z) 3),rfl⟩
    · exact ambientM_true_posDef z
  refine (positive_iff_posDef (metricMatrix_isHermitian L f hz)
    (metricMatrix_eval L f hz)).mp fun v hv ↦ ?_
  have hp := (positive_iff_posDef ha.isHermitian (metricMatrix_eval ambientForm f hz)).mpr ha v hv
  change 0 < (2 * Real.pi)⁻¹ * ambientForm.val f z ![v,Complex.I • v]
  exact mul_pos (by positivity) hp

theorem axis_continuous : Continuous curveAxis := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [curveAxis] <;> fun_prop

theorem surfaceDensity_continuous (q : ↥(closedForms 2 Surface)) (f : Chart 2 Surface)
    {z : V} (hz : z ∈ f.val.target) : ContinuousAt (surfaceDensity q f) z :=
  continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    (metricMatrix_det_contDiffAt q f hz).continuousAt)

theorem curveDensity_regular (q : ↥(closedForms 2 Surface)) {e : OpenPartialHomeomorph Surface V}
    (he : e ∈ maximalAtlas J ω Surface) (f : Chart 2 Surface) {ζ : ℂ} (hz : curveAxis ζ ∈ e.target)
    (hx : e.symm (curveAxis ζ) ∈ f.val.source) :
    ContinuousAt (curveDensity q e f) ζ ∧ curveVector e f ζ ≠ 0 := by
  obtain ⟨hi,hc,hd⟩ := surface_transition he f hz hx
  have hv : ContinuousAt (curveVector e f) ζ :=
    (hc.comp axis_continuous.continuousAt).clm_apply continuousAt_const
  have hne : curveVector e f ζ ≠ 0 := by
    intro h
    have h0 : (![1,0] : V) = 0 := hi (h.trans (map_zero _).symm)
    simpa using congrFun h0 0
  refine ⟨?_,hne⟩
  let p := (f.val ∘ e.symm) ∘ curveAxis
  let v := curveVector e f
  have hp : ContinuousAt p ζ := hd.continuousAt.comp axis_continuous.continuousAt
  have hmem : p ζ ∈ f.val.target := f.val.map_source hx
  have hM (i j : Fin 2) : ContinuousAt (fun ξ ↦ metricMatrix q f (p ξ) i j) ζ :=
    (metricMatrix_entry_smooth q f hmem i j).continuousAt.comp hp
  have hv' (i : Fin 2) : ContinuousAt (fun ξ ↦ v ξ i) ζ :=
    (continuous_apply i).continuousAt.comp hv
  have heq : curveDensity q e f =ᶠ[𝓝 ζ]
      fun ξ ↦ 2 * (star (v ξ) ⬝ᵥ (metricMatrix q f (p ξ) *ᵥ (Complex.I • v ξ))).im := by
    filter_upwards [hp.eventually (f.val.open_target.eventually_mem hmem)] with ξ hξ
    exact metricMatrix_eval q f hξ _ _
  apply ContinuousAt.congr _ heq.symm
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

end KAWA.Ruled
