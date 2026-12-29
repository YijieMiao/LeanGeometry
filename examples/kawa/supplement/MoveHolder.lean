module

public import LeanGeometry.Analysis.PDE.HolderGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-!
# Interpolation for translations in Hölder graph norms

The same argument applies to the global forcing norm and to the disjoint
chart norms. The weight can vanish on a diagonal. No boundedness of the
diameter or lower bound for a positive weight is needed.
-/

public section
namespace LeanGeometry.holderGraph
open Filter
open scoped Topology

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ} {α β C δ : ℝ}

private theorem quotient_bound {x y r : ℝ} (hβ : 0 < β) (ha : β < α) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hsmall : ‖x - y‖ ≤ C * r ^ α)
    (hlarge : ‖x - y‖ ≤ C * δ ^ α) :
    ‖(x - y) / r ^ β‖ ≤ C * δ ^ (α - β) := by
  have h := sub_pos.mpr ha
  rcases hr.eq_or_lt with he | ht
  · rw [← he, Real.zero_rpow hβ.ne', div_zero, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg hδ _)
  rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hr _), div_le_iff₀
    (Real.rpow_pos_of_pos ht _), mul_assoc]
  have hpow (u : ℝ) (hu : 0 ≤ u) : u ^ α = u ^ (α - β) * u ^ β := by
    rw [← Real.rpow_add_of_nonneg hu h.le hβ.le, sub_add_cancel]
  rcases le_total r δ with hrs | hrs
  · rw [hpow r hr] at hsmall
    exact hsmall.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr hrs h.le) (Real.rpow_nonneg hr _)) hC)
  · rw [hpow δ hδ] at hlarge
    exact hlarge.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ hrs hβ.le) (Real.rpow_nonneg hδ _)) hC)

/-- A quantitative estimate on the whole graph. For a spatial translation
of length at most δ, the loss of exponent is exactly the power of δ in
the second bound. -/
theorem norm_le_rpow_of_increment (hd : ∀ q, 0 ≤ d q) (hβ : 0 < β) (ha : β < α)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (u : ↥(holderGraph a b (fun q ↦ d q ^ β)))
    (hv : ∀ p, ‖u.val.1 p‖ ≤ C * δ ^ α)
    (hi : ∀ q, ‖u.val.1 (a q) - u.val.1 (b q)‖ ≤ 2 * C * d q ^ α) :
    ‖u‖ ≤ max (C * δ ^ α) (2 * C * δ ^ (α - β)) := by
  refine (norm_le_iff _ (le_max_of_le_left (mul_nonneg hC
    (Real.rpow_nonneg hδ _)))).mpr ⟨fun p ↦ le_max_of_le_left (hv p),fun q ↦ ?_⟩
  refine le_max_of_le_right (quotient_bound hβ ha (by positivity) (hd q) hδ (hi q) ?_)
  rw [mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hv _) (hv _))

private theorem exists_rpow (hd : ∀ q, 0 ≤ d q) (hβ : 0 < β) (ha : β < α)
    (hC : 0 ≤ C) (f : P → ℝ) (hv : ∀ p, ‖f p‖ ≤ C)
    (hi : ∀ q, ‖f (a q) - f (b q)‖ ≤ C * d q ^ α) :
    ∃ u : ↥(holderGraph a b (fun q ↦ d q ^ β)), ∀ p, u.val.1 p = f p := by
  have h : C ≤ 2 * C := by linarith
  refine exists_of_bound f (fun p ↦ (hv p).trans h) (fun q ↦ ?_)
  have hi' := (hi q).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hd q) α))
  have ht : ‖f (a q) - f (b q)‖ ≤ 2 * C * (1 : ℝ) ^ α := by
    rw [Real.one_rpow, mul_one, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hv _) (hv _))
  simpa only [Real.one_rpow, mul_one] using
    quotient_bound hβ ha (by positivity) (hd q) zero_le_one hi' ht

/-- Realize a family in the full lower-exponent graph, continuously at
the base parameter. Both value bounds and increment bounds are required
only near this parameter. -/
theorem exists_continuousAt_rpow {A : Type*} [TopologicalSpace A] {x : A}
    (hd : ∀ q, 0 ≤ d q) (hβ : 0 < β) (ha : β < α) (hC : 0 ≤ C)
    {r : A → ℝ} (hr : Tendsto r (𝓝 x) (𝓝 0)) (f : A → P → ℝ)
    (hf : ∀ᶠ t in 𝓝 x, (∀ p, ‖f t p‖ ≤ C) ∧
      (∀ q, ‖f t (a q) - f t (b q)‖ ≤ C * d q ^ α) ∧
      0 ≤ r t ∧ ∀ p, ‖f t p - f x p‖ ≤ C * r t ^ α) :
    ∃ u : A → ↥(holderGraph a b (fun q ↦ d q ^ β)), ContinuousAt u x ∧
      ∀ᶠ t in 𝓝 x, ∀ p, (u t).val.1 p = f t p := by
  have he : ∀ᶠ t in 𝓝 x, ∃ v : ↥(holderGraph a b (fun q ↦ d q ^ β)),
      ∀ p, v.val.1 p = f t p :=
    hf.mono fun t h ↦ exists_rpow hd hβ ha hC (f t) h.1 h.2.1
  obtain ⟨s,hs,hs'⟩ := he.exists_mem
  choose! u h using hs'
  have hu : ∀ᶠ t in 𝓝 x, ∀ p, (u t).val.1 p = f t p :=
    eventually_iff_exists_mem.mpr ⟨s,hs,h⟩
  refine ⟨u,?_,hu⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := hr.rpow_const_nhds_zero (hβ.trans ha)
  have hw := hr.rpow_const_nhds_zero (sub_pos.mpr ha)
  have hlim : Tendsto (fun t ↦ max (C * r t ^ α) (2 * C * r t ^ (α - β)))
      (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero,max_self] using (ht.const_mul C).max (hw.const_mul (2 * C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hf, hu] with t h hf'
  have hv (p : P) : (u t - u x).val.1 p = f t p - f x p :=
    congrArg₂ (· - ·) (hf' p) (hu.self_of_nhds p)
  apply norm_le_rpow_of_increment hd hβ ha hC h.2.2.1
  · intro p
    rw [hv]
    exact h.2.2.2 p
  · intro q
    rw [hv,hv,sub_sub_sub_comm,mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2.1 q) (hf.self_of_nhds.2.1 q))

end LeanGeometry.holderGraph
