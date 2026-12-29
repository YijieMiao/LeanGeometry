module

public import CTRegularTransitionDescent
import Mathlib.Tactic.Linarith

/-!
# A common shift near the compact boundary in Collins–Tosatti, p. 17

Combine the comparison near the common poles with uniform bounds on the
remainder of the boundary. The positive shift and the open neighborhood do
not depend on the small positive scale or on the normalized smooth correction.
-/

public section
noncomputable section

open Filter Topology Set

namespace KAWA.CT

theorem min_zero_le_scaledBranch {ν ρ : ℝ} (hν : 0 < ν) (hν₁ : ν < 1) (hρ : 0 ≤ ρ)
    (b : WithBot ℝ) : min b 0 ≤ scaledBranch ν ρ b := by
  rcases eq_or_ne b ⊥ with rfl | hb
  · exact (min_le_left _ _).trans bot_le
  obtain ⟨r, rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [scaledBranch, WithBot.map_coe, ← WithBot.coe_add]
  have h := mul_nonneg (sub_nonneg.mpr hν₁.le) hρ
  rcases le_total r 0 with hr | hr
  · refine (min_le_left _ _).trans (WithBot.coe_le_coe.mpr ?_)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hν₁.le) hr, h]
  · refine (min_le_right _ _).trans ?_
    exact WithBot.coe_le_coe.mpr (add_nonneg (mul_nonneg hν.le hr) h)

variable {X : Type*} [TopologicalSpace X] {A B : X → WithBot ℝ} {L Z : Set X}

/-- The constant shift on the part of the compact boundary outside the pole
neighborhood. Only continuity at the boundary points is needed. -/
theorem exists_shift_away_from_poles (hL : IsCompact L)
    (hA : ∀ x ∈ L, ContinuousAt A x) (hB : ∀ x ∈ L, ContinuousAt B x)
    (hf : ∀ x ∈ L, B x ≠ ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : Set X, IsOpen U ∧ L ⊆ U ∧
      ∀ y ∈ U, A y < min (B y) 0 + ↑C := by
  let V (c : ℝ) := interior {y | A y < min (B y) 0 + ↑c}
  have hmono : Monotone V := by
    intro c d hcd
    exact interior_mono fun _ hy ↦
      lt_of_lt_of_le hy (add_le_add_right (WithBot.coe_le_coe.mpr hcd) _)
  have hcov : L ⊆ ⋃ c, V c := by
    intro x hx
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (hf x hx)
    have hb : min (B x) 0 = ↑(min r 0) := by
      rw [← hr, WithBot.coe_min, WithBot.coe_zero]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, A x < min (B x) 0 + ↑c := by
      rw [hb]
      rcases eq_or_ne (A x) ⊥ with h | h
      · exact ⟨0, by rw [h, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _⟩
      obtain ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.mp h
      refine ⟨s - min r 0 + 1, ?_⟩
      rw [← hs, ← WithBot.coe_add, WithBot.coe_lt_coe]
      linarith
    have hc' : ContinuousAt (fun y ↦ min (B y) 0 + (↑c : WithBot ℝ)) x :=
      continuousAt_add_finite ((hB x hx).min continuousAt_const) (continuousAt_const (y := c))
    exact mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr ((hA x hx).eventually_lt hc' hc)⟩
  obtain ⟨c, hc⟩ := hL.elim_directed_cover V (fun _ ↦ isOpen_interior) hcov hmono.directed_le
  obtain ⟨d, hd⟩ := exists_gt (max c 0)
  exact ⟨d, (le_max_right _ _).trans_lt hd, V d, isOpen_interior,
    hc.trans (hmono ((le_max_left _ _).trans hd.le)), fun _ hy ↦ interior_subset hy⟩

/-- One shift selects the outer branch near the entire compact boundary. The
hypothesis on the open pole neighborhood is supplied by
`compare_of_principalization` after the simultaneous local resolution. -/
theorem exists_boundary_shift (hL : IsCompact L) (hZ : IsOpen Z)
    (hA : ∀ x ∈ L, ContinuousAt A x) (hB : ∀ x ∈ L, ContinuousAt B x)
    (hf : ∀ x ∈ L, x ∉ Z → B x ≠ ⊥)
    (hcmp : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ x ∈ Z, ∀ ρ : ℝ, 0 ≤ ρ →
      A x ≤ scaledBranch ν ρ (B x)) :
    ∃ C : ℝ, 0 < C ∧ ∃ W : Set X, IsOpen W ∧ L ⊆ W ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ x ∈ W, ∀ ρ : ℝ, 0 ≤ ρ →
        max (A x) (scaledBranch ν ρ (B x) + ↑C) = scaledBranch ν ρ (B x) + ↑C := by
  obtain ⟨C, hC, U, hU, hsub, hlt⟩ := exists_shift_away_from_poles
    (hL.inter_right hZ.isClosed_compl) (fun x hx ↦ hA x hx.1)
    (fun x hx ↦ hB x hx.1) (fun x hx ↦ hf x hx.1 hx.2)
  refine ⟨C, hC, Z ∪ U, hZ.union hU, ?_, ?_⟩
  · intro x hx
    exact or_iff_not_imp_left.mpr fun hn ↦ hsub ⟨hx, hn⟩
  filter_upwards [hcmp, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ν hh hν hν₁
  intro x hx ρ hρ
  apply max_eq_right
  rcases hx with hx | hx
  · exact (hh x hx ρ hρ).trans (le_add_of_nonneg_right (WithBot.coe_le_coe.mpr hC.le))
  · exact (hlt x hx).le.trans (add_le_add_left (min_zero_le_scaledBranch hν hν₁ hρ _) _)

/-- Fixed-scale version with the neighborhood comparison on every boundary germ. -/
theorem exists_shift_near_boundary (hL : IsCompact L) (hZ : IsOpen Z)
    (hA : ∀ x ∈ L, ContinuousAt A x) (hB : ∀ x ∈ L, ContinuousAt B x)
    (hf : ∀ x ∈ L, x ∉ Z → B x ≠ ⊥) (hcmp : ∀ x ∈ Z, A x ≤ B x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ L, ∀ᶠ y in 𝓝 x, A y ≤ B y + ↑C := by
  obtain ⟨C, hC, U, hU, hsub, hlt⟩ := exists_shift_away_from_poles
    (hL.inter_right hZ.isClosed_compl) (fun x hx ↦ hA x hx.1)
    (fun x hx ↦ hB x hx.1) (fun x hx ↦ hf x hx.1 hx.2)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  by_cases hz : x ∈ Z
  · filter_upwards [hZ.mem_nhds hz] with y hy
    exact (hcmp y hy).trans (le_add_of_nonneg_right (WithBot.coe_le_coe.mpr hC.le))
  · filter_upwards [hU.mem_nhds (hsub ⟨hx, hz⟩)] with y hy
    exact (hlt y hy).le.trans (add_le_add_left (min_le_left _ _) _)

end KAWA.CT
