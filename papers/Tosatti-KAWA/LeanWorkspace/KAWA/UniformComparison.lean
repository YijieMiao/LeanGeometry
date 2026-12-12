module

public import LeanWorkspace.KAWA.LongPotential
public import LeanWorkspace.KAWA.FlowSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A time-independent speed barrier for the normalized flow -/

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

private theorem small_negative_time (h₀ : IsKahler w₀) (χ : ↥(closedForms n X)) :
    ∃ r : ℝ, -1 < r ∧ r < 0 ∧ IsKahler (w₀ + r • χ) := by
  let := moduleTopology ℝ ↥(closedForms n X)
  let : ContinuousAdd ↥(closedForms n X) := ModuleTopology.continuousAdd ℝ ↥(closedForms n X)
  let : ContinuousSMul ℝ ↥(closedForms n X) := ModuleTopology.continuousSMul ℝ ↥(closedForms n X)
  have hc : Continuous (fun r : ℝ ↦ w₀ + r • χ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), IsKahler (w₀ + r • χ) :=
    (hc.tendsto 0).eventually ((isOpen_IsKahler n X).eventually_mem
      (by change IsKahler (w₀ + (0 : ℝ) • χ); rwa [zero_smul, add_zero]))
  have hr : ∀ᶠ r : ℝ in 𝓝[<] (0 : ℝ), -1 < r :=
    (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds
  exact (hr.and ((show ∀ᶠ r : ℝ in 𝓝[<] (0 : ℝ), r < 0 from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds))).exists

private theorem uniform_test_derivative (hw : IsKahlerRicciFlow w₀ w T)
    (Ω : PositiveVolume n X) (S : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hp : IsKahler (w t)) (x : X) :
    HasDerivAt (fun s ↦ (S - s) * kahlerLog (w s) Ω x +
      flowPotential hw.1 hw.2.2.choose Ω s x + (n : ℝ) * s)
      ((S - t) * (-scalarCurvature (w t) hp x) + (n : ℝ)) t := by
  have hd := (flowPotential_deriv hw.1 hw.2.2.choose Ω (t := t) ⟨ht.1.le, ht.2⟩ x).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  have h := ((((hasDerivAt_id' t).const_sub S).fun_mul
    (hw.hasDerivAt_kahlerLog Ω ht hp x)).fun_add hd).fun_add
      ((hasDerivAt_id' t).const_mul (n : ℝ))
  convert h using 1
  ring

private theorem comparison_all_windows (S : ℝ) (hB : IsKahler (w₀ + S • χ))
    (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 < T → ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X,
        -((S-t) * kahlerLog (w t) Ω x +
          (flowPotential hw.1 hw.2.2.choose Ω t x + (n : ℝ) * t)) ≤ M := by
  have hc : Continuous (fun x ↦ -(S * kahlerLog w₀ Ω x)) := by
    rw [kahlerLog_eq h₀ Ω]
    exact (continuous_const.mul (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous).neg
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro T hT w hw t ht x
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  let F := fun p : X × ℝ ↦ -((S - p.2) * kahlerLog (w p.2) Ω p.1 +
    φ p.2 p.1 + (n : ℝ) * p.2)
  have hcont : ContinuousOn F (univ ×ˢ Ico 0 T) :=
    (((((continuous_const (y := S)).sub continuous_snd).continuousOn.mul
      (hw.1.continuousOn_kahlerLog hw.2.2.choose Ω)).add
        (flowPotential_continuous hw.1 hw.2.2.choose Ω)).add
          ((continuous_const (y := (n : ℝ))).mul continuous_snd).continuousOn).neg
  have hi (y : X) : F (y,0) ≤ max M 0 := by
    have hzero : φ 0 y = 0 := by
      unfold φ
      rw [flowPotential_zero hw.1 hw.2.2.choose Ω hT]
      rfl
    simp only [F, sub_zero, hw.2.1, hzero, add_zero, mul_zero]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact (hM y (mem_univ y)).trans (le_max_left _ _)
  rw [← add_assoc]
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine parabolic_maximum (f := F) (hcont.mono (prod_mono_right hsub)) hi ?_ x
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro s hs y hm
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hu : s ∈ Ico 0 T := ⟨hs.1.le, hs'.2⟩
  have hp := hw.2.2.choose s hu
  let ψ := volumeLogRatio (kahlerVolume (w s) hp) Ω
  have hmin : IsLocalMin (⇑((S-s) • ψ + φ s)) y := by
    refine Eventually.of_forall fun z ↦ ?_
    change (S-s) * ψ y + φ s y ≤ (S-s) * ψ z + φ s z
    have h := hm z
    simp only [F, kahlerLog_eq hp Ω, neg_le_neg_iff, add_le_add_iff_right] at h
    exact h
  have hL := complexLaplacian_minimum hp ((S-s) • ψ + φ s) hmin
  have he := heat_second hp (φ s) s (hw.potential_form Ω hχ hu) Ω hχ S y
  have htr := metricTrace_nonneg hp hB y
  refine ⟨_, (uniform_test_derivative hw Ω S hs' hp y).neg.hasDerivWithinAt, ?_⟩
  exact neg_nonpos.mpr (le_trans hL (sub_nonneg.mp (he.symm ▸ htr)))

private theorem time_change_speed {f : ℝ → ℝ} {d : ℝ} (m : ℝ) (hT : 0 < T) (ht : t ∈ Ico 0 T)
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

private theorem denormalized_value (hw : IsNormalizedFlow w₀ w) (Ω : PositiveVolume n X)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (hd : ∀ A : ℝ, 0 < A → ∀ t ∈ Ico 0 A, ∀ x : X,
      HasDerivWithinAt (fun s ↦ φ s x) (kahlerLog (w t) Ω x - φ t x) (Ico 0 A) t)
    (hT : 0 < T) (ht : t ∈ Ico 0 T) (x : X) :
    let h := denormalize_isFlow hw T hT le_top
    flowPotential h.1 h.2.2.choose Ω t x =
      (1+t) * φ (Real.log (1+t)) x + n * ((1+t) * Real.log (1+t) - t) := by
  intro h
  let f := fun s ↦ (1+s) * φ (Real.log (1+s)) x + n * ((1+s) * Real.log (1+s) - s)
  let g := fun s ↦ flowPotential h.1 h.2.2.choose Ω s x
  have he (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun r ↦ g r - f r) 0 (Ico 0 T) s := by
    have hh := Real.log_pos (lt_add_of_pos_right 1 hT)
    have hm := log_time_maps hT hs
    have hf := time_change_speed (f := fun r ↦ φ r x) n hT hs (hd _ hh _ hm x)
    have hg := flowPotential_deriv h.1 h.2.2.choose Ω hs x
    change HasDerivWithinAt g (kahlerLog (denormalizeFlow w s) Ω x) (Ico 0 T) s at hg
    rw [denormalizeFlow,kahlerLog_smul ((hw _ hh).2.2.choose _ hm)
      (add_pos_of_pos_of_nonneg one_pos hs.1)] at hg
    simpa only [sub_self] using hg.fun_sub hf
  have hfg := (hasDerivWithinAt_ico_iff _ (fun _ ↦ (0 : ℝ)) continuousOn_const).mp he t ht
  have hz : g 0 = 0 := by
    unfold g
    rw [flowPotential_zero h.1 h.2.2.choose Ω hT]
    rfl
  have h0 : f 0 = 0 := by simp [f,hi]
  rw [hz,h0,sub_zero,sub_zero,intervalIntegral.integral_zero] at hfg
  exact sub_eq_zero.mp hfg

/-- Compare at a fixed negative background parameter. This single inequality works
on all time windows, including the initial time. -/
theorem normalized_comparison (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ r M : ℝ, -1 < r ∧ r < 0 ∧ 0 ≤ M ∧
      ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ (φ : ℝ → FunR), φ 0 = 0 →
      (∀ A : ℝ, 0 < A → ∀ t ∈ Ico 0 A, ∀ x : X,
        HasDerivWithinAt (fun s ↦ φ s x) (kahlerLog (w t) Ω x - φ t x) (Ico 0 A) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, (Real.exp t - 1 - r) * (kahlerLog (w t) Ω x - φ t x)
        ≤ M + (1+r) * (φ t x + n * t) := by
  obtain ⟨r,h1,hr,hb⟩ := small_negative_time h₀ χ
  obtain ⟨M,hM,hm⟩ := comparison_all_windows r hb h₀ Ω hχ
  refine ⟨r,M,h1,hr,hM,?_⟩
  intro w hw φ hi hd t ht x
  have he := Real.exp_pos t
  have hs : Real.exp t - 1 ∈ Ico 0 (Real.exp t) :=
    ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht),sub_lt_self _ one_pos⟩
  have h := denormalize_isFlow hw _ he le_top
  have H := hm _ he _ h _ hs x
  have hv := denormalized_value hw Ω hi hd he hs x
  dsimp only at hv
  rw [hv] at H
  have hp := (hw (t+1) (by linarith)).2.2.choose t ⟨ht,lt_add_one t⟩
  have hlog : kahlerLog (denormalizeFlow w (Real.exp t - 1)) Ω x =
      kahlerLog (w t) Ω x + n * t := by
    rw [denormalizeFlow,add_sub_cancel,Real.log_exp,kahlerLog_smul hp he,Real.log_exp]
  rw [hlog,add_sub_cancel,Real.log_exp] at H
  linarith only [H]

end KAWA
