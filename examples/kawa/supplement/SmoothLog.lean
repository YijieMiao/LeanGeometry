module

public import LeanGeometry.Analysis.PDE.HolderLog
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all LeanGeometry.Analysis.PDE.HolderLog

/-!
# Smooth logarithmic ratios in the Hölder graph

Apply the smooth inverse function theorem to the exponential of the
multiplication operator acting on the base density. The invertible
derivative is recovered from the strict logarithmic ratio theorem.
-/

public section
noncomputable section
namespace LeanGeometry.holderGraph
open Filter NormedSpace
open scoped Topology ContDiff

private theorem smooth_inverse_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (M : E →L[ℝ] E →L[ℝ] E) (u : E) (D : E ≃L[ℝ] E)
    (hD : ∀ w, M w u = D w) :
    ∃ F : E → E, ContDiffAt ℝ ∞ F u ∧ HasStrictFDerivAt F (D.symm : E →L[ℝ] E) u ∧
      ∀ᶠ v in 𝓝 u, exp (M (F v)) u = v := by
  let f := fun x ↦ exp (M x) u
  have h0 : f 0 = u := by simp [f]
  have hx : HasStrictFDerivAt exp (1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (M 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have hd : HasStrictFDerivAt f (D : E →L[ℝ] E) 0 := by
    have hs := (ContinuousLinearMap.apply ℝ E u).hasStrictFDerivAt.comp (0 : E)
      (hx.comp 0 M.hasStrictFDerivAt)
    have he : (ContinuousLinearMap.apply ℝ E u).comp
        ((1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)).comp M) = (D : E →L[ℝ] E) :=
      ContinuousLinearMap.ext hD
    rwa [he] at hs
  have hf : ContDiffAt ℝ ∞ f 0 := by
    have he : ContDiffAt ℝ ∞ exp (M 0) := (exp_analytic (𝕂 := ℝ) (M 0)).contDiffAt
    exact (ContinuousLinearMap.apply ℝ E u).contDiff.contDiffAt.comp _
      (he.comp 0 M.contDiff.contDiffAt)
  refine ⟨hd.localInverse f D 0, ?_, ?_, ?_⟩
  · have h := hf.to_localInverse hd.hasFDerivAt (by simp)
    rw [h0] at h
    exact h
  · have h := hd.to_localInverse
    rwa [h0] at h
  · have h := hd.eventually_right_inverse
    rwa [h0] at h

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ}
local notation "G" => (holderGraph a b d)

set_option maxHeartbeats 1200000

/-- The logarithmic ratio is smooth at any uniformly positive base density,
with derivative given by pointwise division by that density. -/
theorem exists_smooth_log_ratio (u : G) {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ u.val.1 p) :
    ∃ (F : G → G) (D : G ≃L[ℝ] G), ContDiffAt ℝ ∞ F u ∧ HasStrictFDerivAt F (D : G →L[ℝ] G) u ∧
      (∀ w p, (D w).val.1 p = w.val.1 p / u.val.1 p) ∧
      ∀ᶠ v in 𝓝 u, ∀ p, 0 < v.val.1 p ∧ (F v).val.1 p = Real.log (v.val.1 p / u.val.1 p) := by
  obtain ⟨_,D,_,hD,_⟩ := exists_strict_log_ratio u hc hu
  have hp (p : P) := hc.trans_le (hu p)
  have hmul (w : G) : mulCLM w u = D.symm w := by
    apply D.injective
    rw [D.apply_symm_apply]
    exact ext fun p ↦ by rw [hD,mulCLM_apply,mul_div_cancel_right₀ _ (hp p).ne']
  obtain ⟨F,hs,hF,he⟩ := smooth_inverse_exp (E := ↥G) (mulCLM (a := a) (b := b) (d := d)) u D.symm hmul
  refine ⟨F,D,hs,hF,hD,?_⟩
  filter_upwards [he] with v hv
  intro p
  have hh : v.val.1 p = Real.exp ((F v).val.1 p) * u.val.1 p := by
    have h := eval_exp (evaluate (a := a) (b := b) (d := d) p) (mulCLM (F v)) ((F v).val.1 p)
      (fun w ↦ mulCLM_apply (F v) w p) u
    rw [hv] at h
    exact h
  rw [hh,mul_div_cancel_right₀ _ (hp p).ne',Real.log_exp]
  exact ⟨mul_pos (Real.exp_pos _) (hp p),rfl⟩

end LeanGeometry.holderGraph
