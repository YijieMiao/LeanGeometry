module

public import ECut
public import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A smooth maximum on the finite locus with continuous values at poles

A primitive of a smooth transition replaces the positive part. Its
affine offset determines the second branch, even when the first entry
is a pole. The operation lies between its first argument and the
ordinary maximum. These bounds give continuity at a pair of poles. -/

public section
noncomputable section
namespace KAWA.CT

open Filter
open scoped ContDiff Topology

local notation "B" => WithBot ℝ

private theorem pair_continuous (M : B → B → B) (χ : ℝ → ℝ) (k : ℝ)
    (hc : Continuous χ) (hl : ∀ a b, a ≤ M a b) (hu : ∀ a b, M a b ≤ max a b)
    (hf : ∀ a b : ℝ, M a b = ↑(a + χ (b - a)))
    (h₁ : ∀ (a : ℝ) (b : B), b ≤ ↑a → M a b = ↑a)
    (h₂ : ∀ (a : B) (b : ℝ), a ≤ ↑(b-1) → M a b = ↑(b + k)) :
    Continuous (Function.uncurry M) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have ha : ContinuousAt (fun q : B × B ↦ q.1) p := continuousAt_fst
  have hb : ContinuousAt (fun q : B × B ↦ q.2) p := continuousAt_snd
  by_cases h : p.2 = ⊥
  · by_cases h' : p.1 = ⊥
    · have he : M p.1 p.2 = ⊥ :=
        bot_unique ((hu _ _).trans (max_le h'.le h.le))
      have ht : Tendsto (fun q : B × B ↦ max q.1 q.2) (𝓝 p) (𝓝 ⊥) := by
        simpa only [h',h,max_self] using ha.max hb
      change Tendsto (Function.uncurry M) (𝓝 p) (𝓝 (M p.1 p.2))
      rw [he]
      have hleft : Tendsto (fun q : B × B ↦ q.1) (𝓝 p) (𝓝 ⊥) := by
        rw [← h']
        exact ha
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hleft ht
        (fun q ↦ hl q.1 q.2) (fun q ↦ hu q.1 q.2)
    · apply ha.congr
      have hlt : p.2 < p.1 := h.trans_lt (bot_lt_iff_ne_bot.mpr h')
      filter_upwards [hb.eventually_lt ha hlt,ha.eventually_ne h'] with q hq hq'
      obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hq'
      change q.1 = M q.1 q.2
      rw [← hr]
      exact (h₁ r q.2 (hq.le.trans_eq hr.symm)).symm
  have hb' : ContinuousAt (fun q : B × B ↦ q.2.unbotD 0) p :=
    (WithBot.tendsto_unbotD 0 h).comp hb
  by_cases h' : p.1 = ⊥
  · have hbound : ContinuousAt (fun q : B × B ↦ (↑(q.2.unbotD 0 - 1) : B)) p :=
      WithBot.continuous_coe.continuousAt.comp (hb'.sub continuousAt_const)
    have hlt : p.1 < (↑(p.2.unbotD 0 - 1) : B) := h'.trans_lt (WithBot.bot_lt_coe _)
    apply (WithBot.continuous_coe.continuousAt.comp (hb'.add (continuousAt_const (y := k)))).congr
    filter_upwards [ha.eventually_lt hbound hlt,hb.eventually_ne h] with q hq hq'
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hq'
    change q.1 < (↑(q.2.unbotD 0 - 1) : B) at hq
    change ↑(q.2.unbotD 0 + k) = M q.1 q.2
    rw [← hr, WithBot.unbotD_coe] at hq ⊢
    exact (h₂ _ _ hq.le).symm
  have ha' : ContinuousAt (fun q : B × B ↦ q.1.unbotD 0) p :=
    (WithBot.tendsto_unbotD 0 h').comp ha
  apply (WithBot.continuous_coe.continuousAt.comp
    (ha'.add (hc.continuousAt.comp (hb'.sub ha')))).congr
  filter_upwards [ha.eventually_ne h',hb.eventually_ne h] with q hq hq'
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hq
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hq'
  change ↑(q.1.unbotD 0 + χ (q.2.unbotD 0 - q.1.unbotD 0)) = M q.1 q.2
  rw [← hr,← hs,WithBot.unbotD_coe,WithBot.unbotD_coe,hf]

/-- A smooth replacement for the maximum on finite arguments, continuous
at all extended arguments and singular precisely at common poles. -/
theorem exists_smooth_pair :
    ∃ (χ : ℝ → ℝ) (k : ℝ) (M : WithBot ℝ → WithBot ℝ → WithBot ℝ),
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ deriv χ x) ∧ (∀ x, deriv χ x ≤ 1) ∧
      (∀ x, 0 ≤ deriv (deriv χ) x) ∧ Continuous (Function.uncurry M) ∧
      (∀ a b, M a b = ⊥ ↔ a = ⊥ ∧ b = ⊥) ∧ (∀ a b, a ≤ M a b) ∧
      (∀ a b : ℝ, M a b = ↑(a + χ (b - a))) ∧
      (∀ (a : ℝ) (b : WithBot ℝ), b ≤ ↑a → M a b = ↑a) ∧
      (∀ (a : WithBot ℝ) (b : ℝ), a ≤ ↑(b-1) → M a b = ↑(b + k)) := by
  obtain ⟨χ,hs,hd,he,hh,hz,ht⟩ := exists_convex_cut
  obtain ⟨k,hk⟩ := convex_cut_tail hs ht
  have hdχ := (contDiff_infty_iff_deriv.mp hs).1
  have hmono : Monotone χ := monotone_of_deriv_nonneg hdχ hd
  have hm : Monotone (fun x ↦ x - χ x) := by
    apply monotone_of_deriv_nonneg (differentiable_id.sub hdχ)
    intro x
    rw [deriv_sub differentiableAt_id (hdχ x),deriv_id]
    exact sub_nonneg.mpr (he x)
  have hχ (r : ℝ) : χ r ≤ max 0 r := by
    rcases le_total r 0 with h|h
    · rw [hz r h]
      exact le_max_left _ _
    have h' := hm h
    simp only [hz 0 le_rfl, sub_zero] at h'
    exact (sub_nonneg.mp h').trans (le_max_right _ _)
  have hk' : k ≤ 0 := by
    have h := hχ 1
    rw [hk 1 le_rfl, max_eq_right zero_le_one] at h
    linarith
  let M (a b : B) : B := WithBot.recBotCoe (C := fun _ ↦ B) (b + ↑k)
    (fun r : ℝ ↦ WithBot.recBotCoe (C := fun _ ↦ B) (↑r) (fun s : ℝ ↦ ↑(r + χ (s-r))) b) a
  have hf (a b : ℝ) : M a b = ↑(a + χ (b-a)) := rfl
  have h₁ (a : ℝ) (b : B) (h : b ≤ ↑a) : M a b = ↑a := by
    rcases eq_or_ne b ⊥ with rfl|h'
    · rfl
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp h'
    rw [hf,hz _ (sub_nonpos.mpr (WithBot.coe_le_coe.mp h)),add_zero]
  have h₂ (a : B) (b : ℝ) (h : a ≤ ↑(b-1)) : M a b = ↑(b + k) := by
    rcases eq_or_ne a ⊥ with rfl|h'
    · rfl
    obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp h'
    have h' := WithBot.coe_le_coe.mp h
    rw [hf,hk _ (by linarith), ← add_assoc, add_sub_cancel]
  have hp (a b : B) : M a b = ⊥ ↔ a = ⊥ ∧ b = ⊥ := by
    rcases eq_or_ne a ⊥ with rfl|ha
    · change b + ↑k = ⊥ ↔ _
      simp
    obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    rcases eq_or_ne b ⊥ with rfl|hb
    · rw [h₁ _ _ bot_le]
      simp
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [hf]
    simp
  have hl (a b : B) : a ≤ M a b := by
    rcases eq_or_ne a ⊥ with rfl|ha
    · exact bot_le
    obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    rcases eq_or_ne b ⊥ with rfl|hb
    · rw [h₁ _ _ bot_le]
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [hf,WithBot.coe_le_coe]
    apply le_add_of_nonneg_right
    rcases le_total (b-a) 0 with h|h
    · exact (hz _ h).ge
    · exact (hz 0 le_rfl).symm.trans_le (hmono h)
  have hu (a b : B) : M a b ≤ max a b := by
    rcases eq_or_ne a ⊥ with rfl|ha
    · rcases eq_or_ne b ⊥ with rfl|hb
      · exact ((hp _ _).mpr ⟨rfl,rfl⟩).le.trans (le_max_left _ _)
      obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
      rw [h₂ _ _ bot_le]
      exact (WithBot.coe_le_coe.mpr (add_le_of_nonpos_right hk')).trans (le_max_right _ _)
    obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    rcases eq_or_ne b ⊥ with rfl|hb
    · rw [h₁ _ _ bot_le]
      exact le_max_left _ _
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
    rcases le_total b a with h|h
    · rw [h₁ a b (WithBot.coe_le_coe.mpr h)]
      exact le_max_left _ _
    have h' := hχ (b-a)
    rw [max_eq_right (sub_nonneg.mpr h)] at h'
    rw [hf]
    exact (WithBot.coe_le_coe.mpr (show a + χ (b-a) ≤ b by linarith)).trans (le_max_right _ _)
  exact ⟨χ,k,M,hs,hd,he,hh,pair_continuous M χ k hs.continuous hl hu hf h₁ h₂,
    hp,hl,hf,h₁,h₂⟩

end KAWA.CT
