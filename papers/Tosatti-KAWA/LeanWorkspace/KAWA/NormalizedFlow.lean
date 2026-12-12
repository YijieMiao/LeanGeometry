module

public import LeanWorkspace.KAWA.Normalization
public import LeanWorkspace.KAWA.RicciScale
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The change of variables between (1.1) and (5.1) for all nonnegative times -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

theorem normalize_isFlow (hw : IsKahlerRicciFlowOn w₀ w ⊤) :
    IsNormalizedFlow w₀ (normalizeFlow w) := by
  intro T hT
  have hS : 0 < Real.exp T - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hT)
  obtain ⟨hs,hi,hp,hd⟩ := hw _ hS le_top
  have hm := exp_time_maps hT
  refine ⟨smooth_metric_change_time hs (a := fun t ↦ Real.exp (-t))
    (fun _ _ ↦ contDiffAt_id.neg.exp) (fun _ _ ↦ contDiffAt_id.exp.sub contDiffAt_const) hm,?_,
    fun _ ht ↦ (hp _ (hm ht)).smul (Real.exp_pos _),?_⟩
  · simp [normalizeFlow,hi]
  intro t ht e z hz
  have hg : HasDerivWithinAt (fun t ↦ Real.exp t - 1) (Real.exp t) (Ico 0 T) t :=
    ((Real.hasDerivAt_exp t).sub_const 1).hasDerivWithinAt
  have ha : HasDerivWithinAt (fun t ↦ Real.exp (-t)) (-Real.exp (-t)) (Ico 0 T) t := by
    simpa using (hasDerivAt_id' t).neg.exp.hasDerivWithinAt (s := Ico 0 T)
  have h := ha.smul ((hd _ (hm ht) e z hz).scomp t hg hm)
  rw [smul_smul,show Real.exp (-t) * Real.exp t = 1 by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero],
    one_smul,neg_smul,← sub_eq_add_neg] at h
  unfold normalizeFlow
  rw [ricciForm_smul (hp _ (hm ht)) (Real.exp_pos _)]
  exact h

theorem denormalize_isFlow (hw : IsNormalizedFlow w₀ w) :
    IsKahlerRicciFlowOn w₀ (denormalizeFlow w) ⊤ := by
  intro T hT _
  have hS : 0 < Real.log (1+T) := Real.log_pos (lt_add_of_pos_right _ hT)
  obtain ⟨hs,hi,hp,hd⟩ := hw _ hS
  have hm := log_time_maps hT
  have ht' (s : ℝ) (hs : s ∈ Ico 0 T) : 0 < 1+s := add_pos_of_pos_of_nonneg one_pos hs.1
  refine ⟨smooth_metric_change_time hs (a := fun s ↦ 1+s)
    (fun _ _ ↦ contDiffAt_const.add contDiffAt_id)
    (fun s hs ↦ (contDiffAt_const.add contDiffAt_id).log (ht' s hs).ne') hm,?_,
    fun s h ↦ (hp _ (hm h)).smul (ht' s h),?_⟩
  · simp [denormalizeFlow,hi]
  intro s ht e z hz
  have ha : HasDerivWithinAt (fun s ↦ 1+s) 1 (Ico 0 T) s :=
    ((hasDerivAt_id' s).const_add 1).hasDerivWithinAt
  have hg : HasDerivWithinAt (fun s ↦ Real.log (1+s)) (1+s)⁻¹ (Ico 0 T) s := by
    simpa only [one_div] using ha.log (ht' s ht).ne'
  have h := ha.smul ((hd _ (hm ht) e z hz).scomp s hg hm)
  rw [smul_smul,mul_inv_cancel₀ (ht' s ht).ne',one_smul,one_smul] at h
  simp only [Function.comp_apply,sub_add_cancel] at h
  unfold denormalizeFlow
  rw [ricciForm_smul (hp _ (hm ht)) (ht' s ht)]
  exact h

theorem normalized_flow_iff : IsNormalizedFlow w₀ (normalizeFlow w) ↔ IsKahlerRicciFlowOn w₀ w ⊤ := by
  refine ⟨fun h T hT _ ↦ ?_,normalize_isFlow⟩
  exact flow_congr hT (denormalize_isFlow h T hT le_top)
    (fun _ ht ↦ (denormalize_normalize w ht.1).symm)

theorem denormalized_flow_iff : IsKahlerRicciFlowOn w₀ (denormalizeFlow w) ⊤ ↔ IsNormalizedFlow w₀ w := by
  refine ⟨fun h ↦ ?_,denormalize_isFlow⟩
  have g := normalize_isFlow h
  rwa [show normalizeFlow (denormalizeFlow w) = w from funext (normalize_denormalize w)] at g

theorem normalized_flow_class (hw : IsNormalizedFlow w₀ w) (h₀ : IsKahler w₀) (ht : 0 ≤ t) :
    classOf n X (w t) = Real.exp (-t) • classOf n X w₀ -
      ((1-Real.exp (-t)) * (2 * Real.pi)) • firstChernClass w₀ h₀ := by
  have hs : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have h := (denormalize_isFlow hw).class_eq h₀ hs (ENNReal.ofReal_lt_top)
  calc
    _ = classOf n X (normalizeFlow (denormalizeFlow w) t) := by rw [normalize_denormalize]
    _ = _ := by
      rw [normalizeFlow,map_smul,h,smul_sub,smul_smul]
      have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      congr 2
      ring_nf
      nlinarith only [congrArg (· * Real.pi) he]

theorem normalized_flow_background (hw : IsNormalizedFlow w₀ w) (h₀ : IsKahler w₀) (η : ↥(closedForms n X))
    (hη : classOf n X η = -(2 * Real.pi) • firstChernClass w₀ h₀) :
    ∃ Ω : PositiveVolume n X, ricciVolume Ω = -η ∧ ∀ t ≥ 0,
      classOf n X (Real.exp (-t) • w₀ + (1-Real.exp (-t)) • η) = classOf n X (w t) := by
  obtain ⟨F,_,hF⟩ := prescribed_ricci_volume h₀ η hη (kahlerVolume w₀ h₀)
  refine ⟨_,hF,?_⟩
  intro t ht
  rw [normalized_flow_class hw h₀ ht,map_add,map_smul,map_smul,hη,smul_smul,mul_neg,
    neg_smul,sub_eq_add_neg,sub_eq_add_neg]

end KAWA
