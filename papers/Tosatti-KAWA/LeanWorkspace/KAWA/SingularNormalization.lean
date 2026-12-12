module

public import LeanWorkspace.KAWA.SingularMaximum
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Upper bounds and constant shifts after KAWA Theorem 4.9

An upper semicontinuous potential on compact X has a real upper bound, even
if it has no finite values. Continuity at finite points gives a continuous
nonnegative weight on all of X. Constant shifts preserve both integrability
and the real Hessian of any smooth local representative.
-/

public section

namespace KAWA

open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ψ : X → WithBot ℝ}

/-- Local real representatives suffice, even if unavailable at every pole. -/
theorem continuous_singularExp_of_local (hu : UpperSemicontinuous ψ)
    (hl : ∀ x, ψ x ≠ ⊥ → ∃ g : X → ℝ, ContinuousAt g x ∧ ∀ᶠ y in 𝓝 x, ψ y = (g y : WithBot ℝ)) :
    Continuous (fun x ↦ singularExp (ψ x)) :=
  (continuous_singularExp_iff ψ).mpr ⟨hu, hl⟩

/-- At finite points the order topology supplies a local real representative. -/
theorem continuous_singularExp_of_upperSemicontinuous (hu : UpperSemicontinuous ψ)
    (hl : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x) : Continuous (singularExp ∘ ψ) := by
  apply continuous_singularExp_of_local hu
  intro x hx
  refine ⟨_, (WithBot.tendsto_unbotD 0 hx).comp (hl x hx), ?_⟩
  filter_upwards [(hl x hx).eventually (lt_mem_nhds (bot_lt_iff_ne_bot.mpr hx))] with y hy
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hy)
  simp only [Function.comp_apply, ← hr, WithBot.unbotD_coe]

theorem isClosed_singularSet (hu : UpperSemicontinuous ψ)
    (hl : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x) : IsClosed {x | ψ x = ⊥} := by
  simpa only [Function.comp_apply, singularExp_eq_zero_iff] using
    isClosed_eq (continuous_singularExp_of_upperSemicontinuous hu hl) (continuous_const (y := 0))

theorem singularExp_shift (a : WithBot ℝ) (b : ℝ) :
    singularExp (a + ((-b : ℝ) : WithBot ℝ)) = singularExp a * Real.exp (-b) := by
  rcases eq_or_ne a ⊥ with rfl | ha
  · rw [WithBot.bot_add, singularExp_bot, zero_mul]
  obtain ⟨t, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
  rw [← WithBot.coe_add, singularExp_coe, singularExp_coe, Real.exp_add]

private theorem upperSemicontinuous_shift (hu : UpperSemicontinuous ψ) (b : ℝ) :
    UpperSemicontinuous (fun x ↦ ψ x + ((-b : ℝ) : WithBot ℝ)) := by
  have he (a c : WithBot ℝ) :
      a + ((-b : ℝ) : WithBot ℝ) < c ↔ a < c + (b : WithBot ℝ) := by
    rw [← WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := b)), add_assoc,
      ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]
  intro x a ha
  exact (hu x _ ((he _ _).mp ha)).mono fun _ hy ↦ (he _ _).mpr hy

/-- The constant chosen after (4.9) is finite, uniform, and preserves all poles.
Upper semicontinuity is enough for this step. -/
theorem singular_normalization [CompactSpace X] (hu : UpperSemicontinuous ψ) :
    ∃ b : ℝ, 0 < b ∧ (∀ x, ψ x ≤ (b : WithBot ℝ)) ∧
      UpperSemicontinuous (fun x ↦ ψ x + ((-b : ℝ) : WithBot ℝ)) ∧
      (∀ x, ψ x + ((-b : ℝ) : WithBot ℝ) ≤ 0) ∧
      (∀ x, ψ x + ((-b : ℝ) : WithBot ℝ) = ⊥ ↔ ψ x = ⊥) := by
  obtain ⟨a, ha⟩ := (hu.upperSemicontinuousOn univ).bddAbove_of_isCompact isCompact_univ
  let b := max 1 (a.unbotD 0)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hab : a ≤ (b : WithBot ℝ) := by
    rcases eq_or_ne a ⊥ with h | h
    · rw [h]
      exact bot_le
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp h
    rw [← hr, WithBot.coe_le_coe]
    unfold b
    rw [← hr, WithBot.unbotD_coe]
    exact le_max_right _ _
  have hx (x : X) : ψ x ≤ (b : WithBot ℝ) := (ha (mem_image_of_mem ψ (mem_univ x))).trans hab
  refine ⟨b, hb, hx, upperSemicontinuous_shift hu b, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (add_le_add_left (hx x) ((-b : ℝ) : WithBot ℝ)).trans_eq ?_
    rw [← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero]
  · simp only [WithBot.add_eq_bot, WithBot.coe_ne_bot, or_false]

/-- The weight used in the maximum principle for Lemma 4.10. The last
identity holds on a whole neighborhood of each regular point, so all local
differential computations may use the real potential minus the constant. -/
theorem singular_normalized_weight [CompactSpace X] (hu : UpperSemicontinuous ψ)
    (hl : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x) :
    ∃ (b : ℝ) (u : X → ℝ), 0 < b ∧ Continuous u ∧ (∀ x, u x ∈ Icc 0 1) ∧
      (∀ x, u x = singularExp (ψ x + ((-b : ℝ) : WithBot ℝ))) ∧
      (∀ x, u x = 0 ↔ ψ x = ⊥) ∧ (∀ x, 0 < u x ↔ ψ x ≠ ⊥) ∧
      ∀ x, ψ x ≠ ⊥ → ∀ᶠ y in 𝓝 x, Real.log (u y) = (ψ y).unbotD 0 - b := by
  obtain ⟨b, hb, _, _, hle, he⟩ := singular_normalization hu
  let u := fun x ↦ singularExp (ψ x + ((-b : ℝ) : WithBot ℝ))
  have hc : Continuous u :=
    ((continuous_singularExp_of_upperSemicontinuous hu hl).mul
      (continuous_const (y := Real.exp (-b)))).congr (fun x ↦ (singularExp_shift (ψ x) b).symm)
  have hp (x : X) : 0 < u x ↔ ψ x ≠ ⊥ := singularExp_pos_iff.trans (not_congr (he x))
  refine ⟨b, u, hb, hc, fun x ↦ ⟨singularExp_nonneg _, singularExp_le_one_iff.mpr (hle x)⟩,
    fun _ ↦ rfl, fun x ↦ singularExp_eq_zero_iff.trans (he x), hp, ?_⟩
  intro x hx
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ((hp x).mpr hx))] with y hy
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp ((hp y).mp hy)
  unfold u
  rw [← hr, WithBot.unbotD_coe, ← WithBot.coe_add, singularExp_coe, Real.log_exp, sub_eq_add_neg]

/-- With the L¹ condition expressed by an integrable representative a.e.,
the same shift supplies a representative for the normalized potential. -/
theorem singular_shift_integrable {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {φ : Y → WithBot ℝ} {g : Y → ℝ} (hg : Integrable g μ)
    (he : ∀ᵐ y ∂μ, φ y = (g y : WithBot ℝ)) (b : ℝ) :
    Integrable (fun y ↦ g y - b) μ ∧
      ∀ᵐ y ∂μ, φ y + ((-b : ℝ) : WithBot ℝ) = ((g y - b : ℝ) : WithBot ℝ) := by
  refine ⟨hg.sub (integrable_const b), ?_⟩
  filter_upwards [he] with y hy
  rw [hy, sub_eq_add_neg, WithBot.coe_add]

/-- On every smooth chart representative both smoothness and the full
second derivative survive normalization. -/
theorem singular_shift_hessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} {z : V} (hg : ContDiffAt ℝ ∞ g z) (b : ℝ) :
    ContDiffAt ℝ ∞ (fun y ↦ g y - b) z ∧
    fderiv ℝ (fderiv ℝ (fun y ↦ g y - b)) z = fderiv ℝ (fderiv ℝ g) z := by
  refine ⟨hg.sub contDiffAt_const, ?_⟩
  have he : fderiv ℝ (fun y ↦ g y - b) = fderiv ℝ g := funext fun _ ↦ fderiv_sub_const b
  rw [he]

end KAWA
