module

public import LeanWorkspace.KAWA.NormalizedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A parabolic comparison with singular weight and an arbitrary starting time

The decaying correction absorbs the entire initial compact cylinder.
The differential inequality is needed only at late spatial maxima. -/

public section
namespace KAWA
open Set Filter
open scoped Topology

theorem asymptotic_comparison {X : Type*} [TopologicalSpace X] [CompactSpace X] {δ S K : ℝ}
    {u : X → ℝ} {f d : ℝ → X → ℝ}
    (hu : Continuous u) (hb : ∀ x, u x ≤ 1) (hδ : 0 < δ) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hc : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun p : X × ℝ ↦ f p.2 p.1) (univ ×ˢ Icc 0 T))
    (hd : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r ↦ f r x) (d t x) t)
    (hm : ∀ t : ℝ, S ≤ t → ∀ x, 0 < u x →
      (∀ y, 0 < u y → f t y + δ * Real.log (u y) ≤ f t x + δ * Real.log (u x)) →
      d t x + f t x + δ * Real.log (u x) ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, 0 < u x →
      f t x + δ * Real.log (u x) ≤ K + D * Real.exp (-t) := by
  obtain ⟨B,hB⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn (hc S hS)
  let D := max B 0 * Real.exp S
  have hD : 0 ≤ D := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  refine ⟨D,hD,?_⟩
  intro t ht x hx
  let g := fun p : X × ℝ ↦ (f p.2 p.1 - D * Real.exp (-p.2)) / δ
  have hg : ContinuousOn g (univ ×ˢ Icc 0 t) :=
    ((hc t ht).sub (continuousOn_const.mul continuousOn_snd.neg.rexp)).div_const δ
  obtain ⟨y,hy,s,hs,H⟩ := exists_singular_max_on hu hg hx ht
  have hmax (z : X) (hz : 0 < u z) (r : ℝ) (hr : r ∈ Icc 0 t) :
      f r z + δ * Real.log (u z) - D * Real.exp (-r) ≤
      f s y + δ * Real.log (u y) - D * Real.exp (-s) := by
    have hh := H z hz r hr
    unfold g at hh
    dsimp only at hh
    field_simp at hh
    linarith only [hh]
  apply sub_le_iff_le_add.mp
  apply (hmax x hx t ⟨ht,le_rfl⟩).trans
  rcases le_or_gt s S with hs'|hs'
  · have h : f s y ≤ B := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hB (y,s) ⟨mem_univ _,hs.1,hs'⟩)
    have h' : B ≤ D * Real.exp (-s) := by
      apply le_trans (le_max_left B 0)
      unfold D
      rw [mul_assoc,← Real.exp_add]
      exact le_mul_of_one_le_right (le_max_right _ _)
        (Real.one_le_exp_iff.mpr (by linarith only [hs']))
    linarith only [h,h',hK,mul_nonpos_of_nonneg_of_nonpos hδ.le (Real.log_nonpos hy.le (hb y))]
  have hsp := hS.trans_lt hs'
  have hupp := hm s hs'.le y hy fun z hz ↦
    (sub_le_sub_iff_right _).mp (hmax z hz s hs)
  have he := ((hasDerivAt_id' s).neg.exp).const_mul D
  have hder := (hd s hsp y).fun_sub he
  have hd' := left_deriv_nonneg_at_max hsp hder.hasDerivWithinAt (by
    intro r hr
    have h := hmax y hy r ⟨hr.1,hr.2.trans hs.2⟩
    change f r y - D * Real.exp (-r) ≤ f s y - D * Real.exp (-s)
    linarith only [h])
  change 0 ≤ d s y - D * (Real.exp (-s) * -1) at hd'
  linarith only [hupp,hd']

end KAWA
