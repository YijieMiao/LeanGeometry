module

public import LeanWorkspace.KAWA.ParabolicComparison
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# A parabolic maximum principle with logarithmic poles, KAWA §4

The potential takes values in the real line with a bottom element for
minus infinity. Its exponential is continuous and vanishes precisely on
the polar set. The maximum argument differentiates only in time.
-/

public section

namespace KAWA

open Set Filter
open scoped Topology

/-- Exponentiation extended to minus infinity by its zero limit. -/
@[expose] noncomputable def singularExp (a : WithBot ℝ) : ℝ :=
  WithBot.recBotCoe (C := fun _ ↦ ℝ) 0 Real.exp a

theorem singularExp_coe (t : ℝ) : singularExp (t : WithBot ℝ) = Real.exp t := rfl

theorem singularExp_bot : singularExp ⊥ = 0 := rfl

theorem singularExp_strictMono : StrictMono singularExp := by
  intro a b hab
  obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hab)
  rcases eq_or_ne a ⊥ with rfl | ha
  · exact Real.exp_pos y
  obtain ⟨x, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
  exact Real.exp_lt_exp.mpr (WithBot.coe_lt_coe.mp hab)

theorem singularExp_nonneg (a : WithBot ℝ) : 0 ≤ singularExp a :=
  singularExp_strictMono.monotone (bot_le : ⊥ ≤ a)

theorem singularExp_eq_zero_iff {a : WithBot ℝ} : singularExp a = 0 ↔ a = ⊥ :=
  singularExp_strictMono.injective.eq_iff (a := a) (b := ⊥)

theorem singularExp_pos_iff {a : WithBot ℝ} : 0 < singularExp a ↔ a ≠ ⊥ :=
  (singularExp_strictMono.lt_iff_lt (a := ⊥) (b := a)).trans bot_lt_iff_ne_bot

theorem log_singularExp_of_pos {a : WithBot ℝ} (ha : 0 < singularExp a) :
    (Real.log (singularExp a) : WithBot ℝ) = a :=
  singularExp_strictMono.injective (Real.exp_log ha)

theorem singularExp_le_one_iff {a : WithBot ℝ} : singularExp a ≤ 1 ↔ a ≤ 0 := by
  have he : singularExp 0 = 1 := Real.exp_zero
  rw [← he, singularExp_strictMono.le_iff_le]

variable {X : Type*} [TopologicalSpace X] {u : X → ℝ}

/-- Upper semicontinuity and local real continuity at every finite point
characterize continuity of the extended exponential. The potential may be
identically minus infinity on an open set. -/
theorem continuous_singularExp_iff (ψ : X → WithBot ℝ) :
    Continuous (fun x ↦ singularExp (ψ x)) ↔ UpperSemicontinuous ψ ∧
      ∀ x, ψ x ≠ ⊥ → ∃ g : X → ℝ, ContinuousAt g x ∧ ∀ᶠ y in 𝓝 x, ψ y = (g y : WithBot ℝ) := by
  constructor
  · intro hc
    constructor
    · intro x b hb
      exact (hc.continuousAt.eventually (gt_mem_nhds (singularExp_strictMono hb))).mono
        fun _ hy ↦ singularExp_strictMono.lt_iff_lt.mp hy
    · intro x hx
      have hp := singularExp_pos_iff.mpr hx
      refine ⟨_, hc.continuousAt.log hp.ne', ?_⟩
      exact (hc.continuousAt.eventually (lt_mem_nhds hp)).mono
        fun _ hy ↦ (log_singularExp_of_pos hy).symm
  · rintro ⟨hu, hl⟩
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases eq_or_ne (ψ x) ⊥ with hx | hx
    · apply tendsto_order.mpr
      simp only [hx, singularExp_bot]
      refine ⟨fun a ha ↦ Eventually.of_forall fun y ↦ ha.trans_le (singularExp_nonneg _), ?_⟩
      intro b hb
      have hlt : ψ x < (Real.log b : WithBot ℝ) := hx ▸ WithBot.bot_lt_coe _
      exact (hu x _ hlt).mono fun y hy ↦
        (singularExp_strictMono hy).trans_eq (Real.exp_log hb)
    · obtain ⟨g, hg, he⟩ := hl x hx
      exact hg.rexp.congr_of_eventuallyEq
        (he.mono fun y hy ↦ congrArg singularExp hy)

/-- The inverse construction is unique even at zeros of u. -/
theorem exists_unique_singularLog (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) :
    ∃! ψ : X → WithBot ℝ, UpperSemicontinuous ψ ∧
      (∀ x, ψ x ≠ ⊥ → ∃ g : X → ℝ, ContinuousAt g x ∧ ∀ᶠ y in 𝓝 x, ψ y = (g y : WithBot ℝ)) ∧
      ∀ x, singularExp (ψ x) = u x := by
  have hl (x : X) : ∃ a, singularExp a = u x := by
    rcases (hn x).eq_or_lt with he | hp
    · exact ⟨⊥, he⟩
    · exact ⟨Real.log (u x), Real.exp_log hp⟩
  choose ψ hψ using hl
  have hc : Continuous (fun x ↦ singularExp (ψ x)) := hu.congr fun x ↦ (hψ x).symm
  obtain ⟨husc, hfinite⟩ := (continuous_singularExp_iff ψ).mp hc
  exact ⟨ψ, ⟨husc, hfinite, hψ⟩, fun θ hθ ↦ funext fun x ↦
    singularExp_strictMono.injective ((hθ.2.2 x).trans (hψ x).symm)⟩

variable [CompactSpace X] {T M : ℝ} {f : X × ℝ → ℝ}

/-- Parabolic maximum principle with a fixed logarithmic pole. The
time derivative is needed only at finite spatial maxima. -/
theorem singular_parabolic_maximum
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hc : ContinuousOn f (univ ×ˢ Icc 0 T))
    (h₀ : ∀ x, 0 < u x → Real.log (u x) + f (x,0) ≤ M)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x, 0 < u x →
      (∀ y, 0 < u y → Real.log (u y) + f (y,t) ≤ Real.log (u x) + f (x,t)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x,s)) d (Iio t) t ∧ d ≤ 0)
    (x : X) (hx : 0 < u x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.log (u x) + f (x,t) ≤ M := by
  let g := fun p : X × ℝ ↦ u p.1 * Real.exp (f p)
  have hg : ContinuousOn g (univ ×ˢ Icc 0 T) :=
    (hu.comp continuous_fst).continuousOn.mul hc.rexp
  have he (y : X) (hy : 0 < u y) (s : ℝ) :
      Real.exp (Real.log (u y) + f (y,s)) = g (y,s) := by
    rw [Real.exp_add, Real.exp_log hy]
  have hi (y : X) : g (y,0) ≤ Real.exp M := by
    rcases (hn y).eq_or_lt with h | h
    · change u y * Real.exp (f (y,0)) ≤ _
      rw [← h, zero_mul]
      exact (Real.exp_pos M).le
    · rw [← he y h, Real.exp_le_exp]
      exact h₀ y h
  rw [← Real.exp_le_exp, he x hx]
  refine parabolic_maximum hg hi ?_ x ht
  intro s hs z hm
  have hz : 0 < u z := by
    rcases (hn z).eq_or_lt with h | h
    · have hp : 0 < u z * Real.exp (f (z,s)) :=
        (mul_pos hx (Real.exp_pos _)).trans_le (hm x)
      rw [← h, zero_mul] at hp
      exact (lt_irrefl _ hp).elim
    · exact h
  obtain ⟨d, hder, hle⟩ := hd s hs z hz (fun y hy ↦ by
    rw [← Real.exp_le_exp, he y hy, he z hz]
    exact hm y)
  exact ⟨_, hder.exp.const_mul (u z),
    mul_nonpos_of_nonneg_of_nonpos hz.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle)⟩

/-- Equivalent maximum principle with the actual extended-real potential.
At a pole the conclusion is automatic, and no differentiability is asked. -/
theorem singular_parabolic_maximum_withBot {ψ : X → WithBot ℝ}
    (hu : UpperSemicontinuous ψ)
    (hl : ∀ x, ψ x ≠ ⊥ → ∃ g : X → ℝ, ContinuousAt g x ∧ ∀ᶠ y in 𝓝 x, ψ y = (g y : WithBot ℝ))
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T))
    (h₀ : ∀ x, ψ x + (f (x,0) : WithBot ℝ) ≤ M)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x, ψ x ≠ ⊥ →
      (∀ y, ψ y + (f (y,t) : WithBot ℝ) ≤ ψ x + (f (x,t) : WithBot ℝ)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x,s)) d (Iio t) t ∧ d ≤ 0)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ψ x + (f (x,t) : WithBot ℝ) ≤ M := by
  rcases eq_or_ne (ψ x) ⊥ with hx | hx
  · rw [hx, WithBot.bot_add]
    exact bot_le
  let v := fun y ↦ singularExp (ψ y)
  have he (y : X) (hy : 0 < v y) (s : ℝ) :
      ((Real.log (v y) + f (y,s) : ℝ) : WithBot ℝ) = ψ y + (f (y,s) : WithBot ℝ) := by
    rw [WithBot.coe_add]
    exact congrArg (· + (f (y,s) : WithBot ℝ)) (log_singularExp_of_pos hy)
  have hv : Continuous v := (continuous_singularExp_iff ψ).mpr ⟨hu, hl⟩
  have hp := singularExp_pos_iff.mpr hx
  rw [← he x hp, WithBot.coe_le_coe]
  refine singular_parabolic_maximum hv (fun y ↦ singularExp_nonneg _) hc ?_ ?_ x hp ht
  · intro y hy
    rw [← WithBot.coe_le_coe, he y hy]
    exact h₀ y
  · intro s hs z hz hm
    apply hd s hs z (singularExp_pos_iff.mp hz)
    intro y
    rcases eq_or_ne (ψ y) ⊥ with hy | hy
    · rw [hy, WithBot.bot_add]
      exact bot_le
    · have hy' := singularExp_pos_iff.mpr hy
      rw [← he y hy', ← he z hz, WithBot.coe_le_coe]
      exact hm y hy'

end KAWA
