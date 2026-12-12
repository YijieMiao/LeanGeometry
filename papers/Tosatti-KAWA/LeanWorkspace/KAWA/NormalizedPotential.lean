module

public import LeanWorkspace.KAWA.LongPotential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The normalized potential equation (5.3) on the entire half-line -/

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

private theorem normalize_speed {f : ℝ → ℝ} {d : ℝ} (m : ℝ) (hT : 0 < T) (_ht : t ∈ Ico 0 T)
    (hd : HasDerivWithinAt f d (Ico 0 (Real.exp T-1)) (Real.exp t-1)) :
    HasDerivWithinAt (fun s ↦ Real.exp (-s) * f (Real.exp s - 1) +
      -m * (s - 1 + Real.exp (-s)))
      (d + m * (-t) - (Real.exp (-t) * f (Real.exp t - 1) +
        -m * (t - 1 + Real.exp (-t)))) (Ico 0 T) t := by
  have h : HasDerivWithinAt (fun s ↦ s) 1 (Ico 0 T) t := (hasDerivAt_id' t).hasDerivWithinAt
  have ha : HasDerivWithinAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) (Ico 0 T) t := by
    simpa using h.neg.exp
  have hg : HasDerivWithinAt (fun s ↦ Real.exp s - 1) (Real.exp t) (Ico 0 T) t :=
    ((Real.hasDerivAt_exp t).sub_const 1).hasDerivWithinAt
  have hc := (ha.fun_mul (hd.scomp t hg (exp_time_maps hT))).fun_add
    (((h.sub_const 1).fun_add ha).const_mul (-m))
  convert hc using 1
  · rfl
  simp only [Function.comp_apply,smul_eq_mul]
  rw [Real.exp_neg]
  field_simp
  ring

private theorem denormalize_speed {f : ℝ → ℝ} {d : ℝ} (m : ℝ) (hT : 0 < T) (ht : t ∈ Ico 0 T)
    (hd : HasDerivWithinAt f (d - f (Real.log (1+t))) (Ico 0 (Real.log (1+T))) (Real.log (1+t))) :
    HasDerivWithinAt (fun s ↦ (1+s) * f (Real.log (1+s)) +
      m * ((1+s) * Real.log (1+s) - s)) (d + m * Real.log (1+t)) (Ico 0 T) t := by
  have h : HasDerivWithinAt (fun s ↦ s) 1 (Ico 0 T) t := (hasDerivAt_id' t).hasDerivWithinAt
  have ha := h.const_add 1
  have hp := add_pos_of_pos_of_nonneg one_pos ht.1
  have hg := ha.log hp.ne'
  have hc := (ha.fun_mul (hd.scomp t hg (log_time_maps hT))).fun_add
    (((ha.fun_mul hg).fun_sub h).const_mul m)
  convert hc using 1
  · rfl
  simp only [Function.comp_apply,smul_eq_mul]
  field_simp
  ring

theorem normalized_iff_potential (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    IsNormalizedFlow w₀ w ↔
      ∃ φ : ℝ → FunR, φ 0 = 0 ∧ ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t := by
  constructor
  · intro hw
    obtain ⟨Φ,h0,H⟩ := long_flow_potential (denormalize_isFlow hw) Ω hχ
    let φ := fun t ↦ Real.exp (-t) • Φ (Real.exp t - 1) +
      (ContMDiffMap.const (-(n:ℝ) * (t-1+Real.exp (-t))) : FunR)
    refine ⟨φ,?_,?_⟩
    · ext x
      change Real.exp (-0) * Φ (Real.exp 0 - 1) x + -(n:ℝ) * (0-1+Real.exp (-0)) = 0
      simp [h0]
    intro T hT
    obtain ⟨hΦ,h⟩ := H _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hT))
    constructor
    · exact smooth_scalar_change_time hΦ (a := fun t ↦ Real.exp (-t))
        (c := fun t ↦ -(n:ℝ) * (t-1+Real.exp (-t)))
        (fun _ _ ↦ contDiffAt_id.neg.exp)
        (fun _ _ ↦ contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_id.neg.exp))
        (fun _ _ ↦ contDiffAt_id.exp.sub contDiffAt_const) (exp_time_maps hT)
    intro t ht
    obtain ⟨he,hp,hd⟩ := h _ (exp_time_maps hT ht)
    refine ⟨?_,(hw T hT).2.2.choose t ht,?_⟩
    · have h₁ : Real.exp (-t) * (Real.exp t - 1) = 1 - Real.exp (-t) := by
        rw [mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      calc
        _ = Real.exp (-t) • denormalizeFlow w (Real.exp t - 1) := (normalize_denormalize w t).symm
        _ = _ := by
          unfold φ
          rw [he,smul_add,smul_add,smul_smul,h₁,ddC_affine]
    · intro x
      have ha := normalize_speed (f := fun s ↦ Φ s x) n hT ht (hd x)
      have hlog := kahlerLog_smul hp (Real.exp_pos (-t)) Ω x
      change kahlerLog (normalizeFlow (denormalizeFlow w) t) Ω x = _ at hlog
      rw [normalize_denormalize,Real.log_exp] at hlog
      rw [hlog]
      exact ha
  · rintro ⟨φ,h0,H⟩
    apply denormalized_flow_iff.mp
    intro T hT _
    obtain ⟨hφ,h⟩ := H _ (Real.log_pos (lt_add_of_pos_right 1 hT))
    let Φ := fun s ↦ (1+s) • φ (Real.log (1+s)) +
      (ContMDiffMap.const ((n:ℝ) * ((1+s)*Real.log (1+s)-s)) : FunR)
    have hΦ : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ Φ p.2 p.1) T := by
      have hg : ∀ s ∈ Ico 0 T, ContDiffAt ℝ ∞ (fun s ↦ Real.log (1+s)) s :=
        fun s hs ↦ (contDiffAt_const.add contDiffAt_id).log
          (add_pos_of_pos_of_nonneg one_pos hs.1).ne'
      exact smooth_scalar_change_time hφ (a := fun s ↦ 1+s)
        (c := fun s ↦ (n:ℝ) * ((1+s)*Real.log (1+s)-s))
        (fun _ _ ↦ contDiffAt_const.add contDiffAt_id)
        (fun s hs ↦ contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).mul
          (hg s hs)).sub contDiffAt_id)) hg (log_time_maps hT)
    have hi : Φ 0 = 0 := by
      ext x
      change (1+0) * φ (Real.log (1+0)) x + (n:ℝ) * ((1+0)*Real.log (1+0)-0) = 0
      simp [h0]
    have eq (s : ℝ) (hs : s ∈ Ico 0 T) :
        denormalizeFlow w s = w₀ + s • χ + ddC n X (Φ s) := by
      have hp := add_pos_of_pos_of_nonneg one_pos hs.1
      unfold denormalizeFlow Φ
      rw [(h _ (log_time_maps hT hs)).1,ddC_affine,smul_add,smul_add,smul_smul,smul_smul,
        Real.exp_neg,Real.exp_log hp,mul_inv_cancel₀ hp.ne',one_smul,mul_sub,mul_one,
        mul_inv_cancel₀ hp.ne',add_sub_cancel_left]
    refine flow_congr hT (scalar_solution_is_flow hT Ω hχ hΦ hi ?_) (fun _ hs ↦ eq _ hs)
    intro s hs
    rw [← eq s hs]
    have hp := add_pos_of_pos_of_nonneg one_pos hs.1
    obtain ⟨_,hk,hd⟩ := h _ (log_time_maps hT hs)
    refine ⟨hk.smul hp,fun x ↦ ?_⟩
    rw [denormalizeFlow,kahlerLog_smul hk hp]
    exact denormalize_speed (f := fun t ↦ φ t x) n hT hs (hd x)

end KAWA
