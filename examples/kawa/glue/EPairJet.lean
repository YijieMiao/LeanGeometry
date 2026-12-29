module

public import EBlendLevi
public import CTBarrier
import Mathlib.Tactic.Linarith

/-! # The chart bound at finite points of a regularized maximum -/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
variable {n : ℕ}
local notation "Q" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The smoothness and matrix inequality needed at a finite point. -/
@[expose] def ChartLower (A B : Mat) (z : Q) (f : Q → ℝ) : Prop :=
  ContDiffAt ℝ ∞ f z ∧ B ≤ A + leviMatrix (fderiv ℝ (fderiv ℝ f) z)

variable {A B : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ} {u v : (Fin n → ℂ) → WithBot ℝ}

private theorem congr_lower {f g : Q → ℝ} (h : ChartLower A B z f)
    (he : g =ᶠ[𝓝 z] f) : ChartLower A B z g := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact h.2

/-- A pole of either branch is harmless when the other branch is finite.
Near such a point the combined potential is the finite branch up to a
constant. At two finite branches use the convex Hessian inequality. -/
theorem pair_jet {χ : ℝ → ℝ} {k : ℝ} {M : WithBot ℝ → WithBot ℝ → WithBot ℝ}
    (hs : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ deriv χ x) (ho : ∀ x, deriv χ x ≤ 1)
    (hc : ∀ x, 0 ≤ deriv (deriv χ) x)
    (hp₀ : ∀ a b, M a b = ⊥ ↔ a = ⊥ ∧ b = ⊥)
    (hfin : ∀ a b : ℝ, M a b = ↑(a + χ (b - a)))
    (hl : ∀ (a : ℝ) (b : WithBot ℝ), b ≤ ↑a → M a b = ↑a)
    (hr : ∀ (a : WithBot ℝ) (b : ℝ), a ≤ ↑(b-1) → M a b = ↑(b + k))
    (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (hf : u z ≠ ⊥ → ChartLower A B z (fun y ↦ (u y).unbotD 0))
    (hg : v z ≠ ⊥ → ChartLower A B z (fun y ↦ (v y).unbotD 0))
    (hz : M (u z) (v z) ≠ ⊥) :
    ChartLower A B z (fun y ↦ (M (u y) (v y)).unbotD 0) := by
  by_cases hx : u z = ⊥
  · have hy : v z ≠ ⊥ := fun h ↦ hz ((hp₀ _ _).mpr ⟨hx,h⟩)
    have h := hg hy
    have ha : ChartLower A B z (fun y ↦ (v y).unbotD 0 + k) :=
      ⟨h.1.add contDiffAt_const,by rw [levi_shift (h.1.of_le (by simp)) k]; exact h.2⟩
    apply congr_lower ha
    obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hy
    have h₁ : u z < ↑(b-2) := by rw [hx]; exact WithBot.bot_lt_coe _
    have h₂ : (↑(b-1) : WithBot ℝ) < v z := by
      rw [← hb]; exact WithBot.coe_lt_coe.mpr (sub_lt_self _ one_pos)
    filter_upwards [hu.eventually (gt_mem_nhds h₁),hv.eventually (lt_mem_nhds h₂)] with y h₃ h₄
    obtain ⟨r,hry⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h₄)
    rw [← hry] at h₄ ⊢
    have ht := WithBot.coe_lt_coe.mp h₄
    rw [hr _ _ (le_trans (le_of_lt h₃) (WithBot.coe_le_coe.mpr (by linarith)))]
    simp only [WithBot.unbotD_coe]
  by_cases hy : v z = ⊥
  · apply congr_lower (hf hx)
    have ha : v z < u z := hy.symm ▸ bot_lt_iff_ne_bot.mpr hx
    filter_upwards [hu.eventually_ne hx, hv.eventually_lt hu ha] with y h₁ h₂
    obtain ⟨r,hr'⟩ := WithBot.ne_bot_iff_exists.mp h₁
    rw [← hr'] at h₂ ⊢
    rw [hl _ _ h₂.le]
  obtain ⟨hf',hf''⟩ := hf hx
  obtain ⟨hg',hg''⟩ := hg hy
  have hj : ChartLower A B z (fun y ↦ (u y).unbotD 0 + χ ((v y).unbotD 0 - (u y).unbotD 0)) := by
    refine ⟨hf'.add (hs.contDiffAt.comp z (hg'.sub hf')),?_⟩
    exact levi_blend (hf'.of_le (by simp)) (hg'.of_le (by simp)) hs hn ho hc hf'' hg''
  apply congr_lower hj
  filter_upwards [hu.eventually_ne hx,hv.eventually_ne hy] with y h₁ h₂
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h₁
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp h₂
  simp only [← ha,← hb,hfin,WithBot.unbotD_coe]

end KAWA.CT
