module

public import CurveExpand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # KAWA §3.5 on arbitrary compact connected Kähler curves

The degree used here is the integral of the Ricci form. No presentation
as a quotient or choice of a constant-curvature metric enters this result.
-/

public section
noncomputable section
namespace KAWA
open Filter Set
open scoped ContDiff Manifold Topology ENNReal
local notation "V" => (Fin 1 → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {p : ↥(closedForms 1 X)}
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

theorem integral_class (hp : IsKahler p) (q : ↥(closedForms 1 X)) :
    classOf 1 X q =
      (topPowerIntegral hp q / kahlerMetricVolume hp) • classOf 1 X p := by
  obtain ⟨r,hr⟩ := curve_class hp q
  rw [← map_smul] at hr
  rw [topPowerIntegral_eq_of_class_eq hp hr,topPowerIntegral_smul,pow_one,
    topPowerIntegral_eq_volume hp hp,← kahlerMetricVolume,Nat.factorial_one,Nat.cast_one,
    one_mul,mul_div_cancel_right₀ _ (kahlerMetricVolume_pos hp).ne']
  rw [map_smul] at hr
  exact hr

theorem curve_class_injective (hp : IsKahler p) :
    Function.Injective (fun t : ℝ ↦ t • classOf 1 X p) := by
  intro t s h
  change t • classOf 1 X p = s • classOf 1 X p at h
  rw [← map_smul,← map_smul] at h
  have he := topPowerIntegral_eq_of_class_eq hp h
  rw [topPowerIntegral_smul,topPowerIntegral_smul,pow_one,pow_one] at he
  exact mul_right_cancel₀ (topPowerIntegral_pos_of_mem hp ⟨_,hp,rfl⟩).ne' he

@[expose] def curveBasis (hp : IsKahler p) : ℝ ≃ₗ[ℝ] H11 1 X :=
  LinearEquiv.ofBijective
    { toFun := fun r ↦ r • classOf 1 X p
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := by intros; simp only [smul_eq_mul,RingHom.id_apply,smul_smul] }
    ⟨curve_class_injective hp,fun x ↦ by
      obtain ⟨q,rfl⟩ := (ddC 1 X).range.mkQ_surjective x
      exact ⟨_,(integral_class hp q).symm⟩⟩

theorem curveBasis_apply (hp : IsKahler p) (r : ℝ) :
    curveBasis hp r = r • classOf 1 X p := rfl

theorem curve_degree_flow (hp : IsKahler p) :
    let D := topPowerIntegral hp (ricciForm p hp)
    let A := kahlerMetricVolume hp
    let T := if 0 < D then ENNReal.ofReal (A/D) else ⊤
    (∀ t : ℝ, classOf 1 X p - (2 * Real.pi * t) • firstChernClass p hp =
      (1 - t * (D/A)) • classOf 1 X p) ∧
    (∀ t : ℝ, classOf 1 X p - (2 * Real.pi * t) • firstChernClass p hp ∈
      kahlerCone 1 X ↔ 0 < A - t*D) ∧ flowTime p = T ∧
    ∃ w, IsForwardMaximal p w T ∧
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
        classOf 1 X (w t) = (1 - t * (D/A)) • classOf 1 X p ∧ flowVol hp w t = A - t*D := by
  let D := topPowerIntegral hp (ricciForm p hp)
  let A := kahlerMetricVolume hp
  let T := if 0 < D then ENNReal.ofReal (A/D) else ⊤
  have hA : 0 < A := kahlerMetricVolume_pos hp
  have he (t : ℝ) : classOf 1 X p - (2 * Real.pi * t) • firstChernClass p hp =
      (1 - t * (D/A)) • classOf 1 X p := by
    rw [mul_comm (2 * Real.pi) t,← smul_smul,← ricciVolume_class hp (kahlerVolume p hp),
      ← ricciForm,integral_class hp (ricciForm p hp),smul_smul,sub_smul,one_smul]
  have hc (t : ℝ) : classOf 1 X p - (2 * Real.pi * t) • firstChernClass p hp ∈
      kahlerCone 1 X ↔ 0 < A - t*D := by
    rw [he,curve_cone hp,sub_pos,← mul_div_assoc,div_lt_iff₀ hA,one_mul,sub_pos]
  have ht : flowTime p = T := by
    apply flowTime_of_class_test hp
    intro t ht
    rw [hc]
    unfold T
    split
    · rename_i hd
      rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hA hd),lt_div_iff₀ hd,sub_pos]
    rename_i hd
    exact iff_of_true (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht
      (le_of_not_gt hd)).trans_lt hA)) ENNReal.ofReal_lt_top
  obtain ⟨w,hw⟩ := forward_solution_at hp ht
  refine ⟨he,hc,ht,w,hw,?_⟩
  intro t h₁ h₂
  have hx := (hw.2.1.class_eq hp h₁ h₂).trans (he t)
  have hk := hw.2.1.kahler_at_time h₁ h₂
  refine ⟨hx,?_⟩
  rw [flowVol_eq hp hk,curve_volume_of_class hp hk hx]
  change (1 - t * (D/A)) * A = A - t*D
  field_simp

end KAWA
