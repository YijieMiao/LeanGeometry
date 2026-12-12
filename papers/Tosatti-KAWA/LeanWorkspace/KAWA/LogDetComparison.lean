module

public import LeanWorkspace.KAWA.ParabolicComparison
public import LeanWorkspace.KAWA.DeterminantOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# The log determinant comparison argument of Theorem 3.4

The local input is the second derivative identity along the real and
imaginary lines through a point in each complex direction. The order of
the two matrices at an extremum is a consequence of the identity.
-/

public section

namespace KAWA

open Matrix Set Filter
open scoped Topology MatrixOrder ComplexOrder

/-- The one-dimensional second derivative test in the necessary direction. -/
theorem second_deriv_nonpos_at_max {f D : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ r in 𝓝 0, HasDerivAt f (D r) r) (h₂ : HasDerivAt D d 0)
    (hm : ∀ r, f r ≤ f 0) : d ≤ 0 := by
  have hmax : IsLocalMax f 0 := Eventually.of_forall hm
  have h₀ := hmax.hasDerivAt_eq_zero h.self_of_nhds
  by_contra! hd
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < slope D 0 r :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp h₂).2 (Ioi_mem_nhds hd)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hs.and (h.filter_mono nhdsWithin_le_nhds))
  have hD : ∀ y ∈ Icc 0 u, HasDerivAt f (D y) y := by
    intro y hy
    rcases hy.1.eq_or_lt with he | hp
    · rw [← he]
      exact h.self_of_nhds
    exact (hsub (show y ∈ Ioc 0 u from ⟨hp, hy.2⟩)).2
  have hc : ContinuousOn f (Icc 0 u) :=
    fun y hy ↦ (hD y hy).continuousAt.continuousWithinAt
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f D hu hc
    (fun y hy ↦ hD y (Ioo_subset_Icc_self hy))
  have hslope : 0 < slope D 0 c := (hsub (Ioo_subset_Ioc_self hc')).1
  rw [slope_def_field, h₀, sub_zero, sub_zero, he] at hslope
  exact hslope.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm u)) (sub_nonneg.mpr hu.le)) hc'.1.le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- For positive definite matrices, an order comparison of the real parts
of their quadratic forms is enough to compare their log determinants. -/
theorem log_det_le_of_form_le (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ z : ι → ℂ, (star z ⬝ᵥ (A *ᵥ z)).re ≤ (star z ⬝ᵥ (B *ᵥ z)).re) :
    Real.log A.det.re ≤ Real.log B.det.re := by
  apply log_det_le_log_det hA
  apply Matrix.le_iff.mpr
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.isHermitian.sub hA.isHermitian) ?_
  intro z
  have h₁ := (Complex.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg z)).2
  have h₂ := (Complex.nonneg_iff.mp (hB.posSemidef.dotProduct_mulVec_nonneg z)).2
  rw [sub_mulVec, dotProduct_sub, Complex.nonneg_iff, Complex.sub_re, Complex.sub_im]
  exact ⟨sub_nonneg.mpr (h z), by rw [← h₁, ← h₂, sub_zero]⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : ℝ}

/-- Uniqueness for a difference satisfying a parabolic log determinant
equation. For a complex Hessian the two curves are the coordinate lines
in directions `z` and `i z`. The factor four converts the sum of the two
ordinary second derivatives to the complex Hessian quadratic form. -/
theorem parabolic_log_det_zero {f : X × ℝ → ℝ} {A B : X × ℝ → Matrix ι ι ℂ}
    (hc : ContinuousOn f (univ ×ˢ Ico 0 T)) (h₀ : ∀ x, f (x, 0) = 0)
    (hA : ∀ t ∈ Ioo 0 T, ∀ x, (A (x, t)).PosDef)
    (hB : ∀ t ∈ Ioo 0 T, ∀ x, (B (x, t)).PosDef)
    (hflow : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivWithinAt (fun s ↦ f (x, s))
      (Real.log ((A (x, t)).det.re / (B (x, t)).det.re)) (Iio t) t)
    (hspace : ∀ t ∈ Ioo 0 T, ∀ x, ∀ z : ι → ℂ, ∃ p q : ℝ → X, ∃ D : ℝ → ℝ,
      p 0 = x ∧ q 0 = x ∧
      (∀ᶠ r in 𝓝 0, HasDerivAt (fun s ↦ f (p s, t) + f (q s, t)) (D r) r) ∧
      HasDerivAt D (4 * ((star z ⬝ᵥ (A (x, t) *ᵥ z)).re -
        (star z ⬝ᵥ (B (x, t) *ᵥ z)).re)) 0)
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 T) : f (x, t) = 0 := by
  have hlog : ∀ u ∈ Ioo 0 T, ∀ y,
      Real.log ((A (y, u)).det.re / (B (y, u)).det.re) =
      Real.log (A (y, u)).det.re - Real.log (B (y, u)).det.re := by
    intro u hu y
    exact Real.log_div (Complex.pos_iff.mp (hA u hu y).det_pos).1.ne'
      (Complex.pos_iff.mp (hB u hu y).det_pos).1.ne'
  refine parabolic_zero_of_extrema hc h₀ ?_ ?_ x ht
  · intro u hu y hm
    refine ⟨_, hflow u hu y, ?_⟩
    rw [hlog u hu y]
    refine sub_nonpos.mpr (log_det_le_of_form_le (hA u hu y) (hB u hu y) ?_)
    intro z
    obtain ⟨p, q, D, hp, hq, hd, hd'⟩ := hspace u hu y z
    have hle := second_deriv_nonpos_at_max hd hd' (fun r ↦ by
      rw [hp, hq]
      exact add_le_add (hm (p r)) (hm (q r)))
    linarith only [hle]
  · intro u hu y hm
    refine ⟨_, hflow u hu y, ?_⟩
    rw [hlog u hu y]
    refine sub_nonneg.mpr (log_det_le_of_form_le (hB u hu y) (hA u hu y) ?_)
    intro z
    obtain ⟨p, q, D, hp, hq, hd, hd'⟩ := hspace u hu y z
    have hle := second_deriv_nonpos_at_max
      (f := fun s ↦ -(f (p s, u) + f (q s, u))) (D := fun s ↦ -D s)
      (hd.mono fun _ h ↦ h.fun_neg) hd'.fun_neg (fun r ↦ by
        rw [hp, hq]
        exact neg_le_neg (add_le_add (hm (p r)) (hm (q r))))
    linarith only [hle]

/-- Two potentials with common initial values, background matrix `H`, and
positive density `Ω` agree. The spatial input records the directional entries
of the complex Hessian separately for each potential in a common chart. -/
theorem parabolic_log_det_unique {φ ψ : X × ℝ → ℝ}
    {H A B : X × ℝ → Matrix ι ι ℂ} {Ω : X × ℝ → ℝ}
    {line : X → (ι → ℂ) → ℝ → X} (hline : ∀ x z, line x z 0 = x)
    (hφ : ContinuousOn φ (univ ×ˢ Ico 0 T)) (hψ : ContinuousOn ψ (univ ×ˢ Ico 0 T))
    (h₀ : ∀ x, φ (x, 0) = ψ (x, 0))
    (hΩ : ∀ t ∈ Ioo 0 T, ∀ x, 0 < Ω (x, t))
    (hA : ∀ t ∈ Ioo 0 T, ∀ x, (A (x, t)).PosDef)
    (hB : ∀ t ∈ Ioo 0 T, ∀ x, (B (x, t)).PosDef)
    (hdφ : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivWithinAt (fun s ↦ φ (x, s))
      (Real.log ((A (x, t)).det.re / Ω (x, t))) (Iio t) t)
    (hdψ : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivWithinAt (fun s ↦ ψ (x, s))
      (Real.log ((B (x, t)).det.re / Ω (x, t))) (Iio t) t)
    (h₂φ : ∀ t ∈ Ioo 0 T, ∀ x, ∀ z : ι → ℂ, ∃ D : ℝ → ℝ,
      (∀ᶠ r in 𝓝 0, HasDerivAt (fun s ↦
        φ (line x z s, t) + φ (line x (Complex.I • z) s, t)) (D r) r) ∧
      HasDerivAt D (4 * (star z ⬝ᵥ ((A (x, t) - H (x, t)) *ᵥ z)).re) 0)
    (h₂ψ : ∀ t ∈ Ioo 0 T, ∀ x, ∀ z : ι → ℂ, ∃ D : ℝ → ℝ,
      (∀ᶠ r in 𝓝 0, HasDerivAt (fun s ↦
        ψ (line x z s, t) + ψ (line x (Complex.I • z) s, t)) (D r) r) ∧
      HasDerivAt D (4 * (star z ⬝ᵥ ((B (x, t) - H (x, t)) *ᵥ z)).re) 0)
    (x : X) {t : ℝ} (ht : t ∈ Ico 0 T) : φ (x, t) = ψ (x, t) := by
  apply sub_eq_zero.mp
  refine parabolic_log_det_zero (hφ.sub hψ) (fun y ↦ sub_eq_zero.mpr (h₀ y)) hA hB ?_ ?_ x ht
  · intro u hu y
    have h := (hdφ u hu y).fun_sub (hdψ u hu y)
    have ha := (Complex.pos_iff.mp (hA u hu y).det_pos).1.ne'
    have hb := (Complex.pos_iff.mp (hB u hu y).det_pos).1.ne'
    rw [Real.log_div ha (hΩ u hu y).ne', Real.log_div hb (hΩ u hu y).ne',
      sub_sub_sub_cancel_right] at h
    rw [Real.log_div ha hb]
    exact h
  · intro u hu y z
    obtain ⟨D, hd, hd'⟩ := h₂φ u hu y z
    obtain ⟨E, he, he'⟩ := h₂ψ u hu y z
    refine ⟨line y z, line y (Complex.I • z), D - E, hline y _, hline y _, ?_, ?_⟩
    · filter_upwards [hd, he] with r hr hr'
      simp only [Pi.sub_apply, sub_add_sub_comm]
      exact hr.fun_sub hr'
    · have h := hd'.sub he'
      rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, Complex.sub_re,
        Complex.sub_re, ← mul_sub, sub_sub_sub_cancel_right] at h
      exact h

end KAWA
