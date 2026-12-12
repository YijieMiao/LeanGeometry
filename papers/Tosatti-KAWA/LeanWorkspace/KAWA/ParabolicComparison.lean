module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Compact parabolic comparison for Theorem 3.4 (pp. 12–13)

The hypotheses involve only spatial extrema at a single time. The proof
takes a maximum over the full cylinder and uses the left derivative, so
the argument includes a maximum attained at the final time.
-/

public section

namespace KAWA

open Set Filter
open scoped Topology

/-- At a maximum on a left interval the left derivative is nonnegative. -/
theorem left_deriv_nonneg_at_max {f : ℝ → ℝ} {t d : ℝ} (ht : 0 < t)
    (hd : HasDerivWithinAt f d (Iio t) t) (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd)
  have h₀ : ∀ᶠ s in 𝓝[<] t, 0 < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  have h₁ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  filter_upwards [h₀, h₁] with s hs hst
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs.le, hst.le⟩)) (sub_nonpos.mpr hst.le)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {T M : ℝ} {f : X × ℝ → ℝ}

/-- A strictly negative left derivative at every positive-time spatial
maximum forces the global upper bound to hold throughout the cylinder. -/
theorem parabolic_maximum_strict
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, f (x, 0) ≤ M)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x, (∀ y, f (y, t) ≤ f (x, t)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x, s)) d (Iio t) t ∧ d < 0)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) : f (x, t) ≤ M := by
  have hxt : (x, t) ∈ (univ : Set X) ×ˢ Icc 0 T := ⟨mem_univ x, ht⟩
  obtain ⟨⟨z, u⟩, hu, hm⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn
    ⟨(x, t), hxt⟩ hc
  have hu' : u ∈ Icc 0 T := hu.2
  have hmax : ∀ y : X, ∀ s ∈ Icc 0 T, f (y, s) ≤ f (z, u) :=
    fun y s hs ↦ hm (show (y, s) ∈ (univ : Set X) ×ˢ Icc 0 T from ⟨mem_univ y, hs⟩)
  refine (hmax x t ht).trans ?_
  rcases hu'.1.eq_or_lt with he | hp
  · rw [← he]
    exact h₀ z
  · obtain ⟨d, hder, hneg⟩ := hd u ⟨hp, hu'.2⟩ z (fun y ↦ hmax y u hu')
    have hd₀ := left_deriv_nonneg_at_max hp hder
      (fun s hs ↦ hmax z s ⟨hs.1, hs.2.trans hu'.2⟩)
    exact (hneg.not_ge hd₀).elim

/-- Weak parabolic maximum principle via the perturbation `f(x,t) - εt`. -/
theorem parabolic_maximum
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, f (x, 0) ≤ M)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x, (∀ y, f (y, t) ≤ f (x, t)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x, s)) d (Iio t) t ∧ d ≤ 0)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) : f (x, t) ≤ M := by
  by_contra! h
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr h) t
  let g : X × ℝ → ℝ := fun p ↦ f p - ε * p.2
  have hgc : ContinuousOn g (univ ×ˢ Icc 0 T) :=
    hc.sub (continuous_const.mul continuous_snd).continuousOn
  have hg₀ : ∀ y, g (y, 0) ≤ M := fun y ↦ by
    simpa only [g, mul_zero, sub_zero] using h₀ y
  have hg : g (x, t) ≤ M := by
    refine parabolic_maximum_strict hgc hg₀ ?_ x ht
    intro u hu z hm
    have hmax : ∀ y, f (y, u) ≤ f (z, u) := fun y ↦ (sub_le_sub_iff_right (ε * u)).mp (hm y)
    obtain ⟨d, hder, hnonpos⟩ := hd u hu z hmax
    refine ⟨d - ε * 1, ?_, by linarith only [hnonpos, hε]⟩
    exact hder.fun_sub ((hasDerivWithinAt_id u (Iio u)).const_mul ε)
  change f (x, t) - ε * t ≤ M at hg
  linarith only [hg, hsmall]

/-- Symmetric comparison on the half-open time interval of Theorem 3.4.
For the flow, the spatial derivative signs still require the complex
Hessian test and comparison of the volume forms. -/
theorem parabolic_zero_of_extrema
    (hc : ContinuousOn f (univ ×ˢ Ico 0 T)) (h₀ : ∀ x, f (x, 0) = 0)
    (hmax : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, f (y, t) ≤ f (x, t)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x, s)) d (Iio t) t ∧ d ≤ 0)
    (hmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, f (x, t) ≤ f (y, t)) →
      ∃ d : ℝ, HasDerivWithinAt (fun s ↦ f (x, s)) d (Iio t) t ∧ 0 ≤ d)
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 T) : f (x, t) = 0 := by
  have hc' : ContinuousOn f (univ ×ˢ Icc 0 t) :=
    hc.mono (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans_lt ht.2⟩)
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
  have ht' : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  apply le_antisymm
  · exact parabolic_maximum hc' (fun y ↦ (h₀ y).le) (fun u hu ↦ hmax u (hsub hu)) x ht'
  · have hneg : (-f) (x, t) ≤ 0 := by
      refine parabolic_maximum hc'.neg (fun y ↦ by rw [Pi.neg_apply, h₀, neg_zero]) ?_ x ht'
      intro u hu z hm
      obtain ⟨d, hder, hd⟩ := hmin u (hsub hu) z (fun y ↦ neg_le_neg_iff.mp (hm y))
      exact ⟨-d, hder.fun_neg, neg_nonpos.mpr hd⟩
    exact neg_nonpos.mp hneg

end KAWA
