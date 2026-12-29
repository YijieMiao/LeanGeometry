module

public import PerturbedHeat
import LeanGeometry.Analysis.PDE.LogDetComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Whole-space Schauder upgrade by comparison

A global quadratic barrier permits comparison on the noncompact spatial domain.
The bound on a given classical solution is used only for uniqueness. The
Hölder constant for its real Hessian depends only on the forcing bound and
the frozen operator on the prescribed slab, including both time faces.
-/

noncomputable section
namespace KAWA.Frozen

open Set Filter Matrix
open scoped Topology NNReal ENNReal RealInnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {n : Type*} [Fintype n] [DecidableEq n] {T B : ℝ}
local notation "EU" => EuclideanSpace ℝ n
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) T) (univ : Set EU)

section Lines
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem line_second {g : E → ℝ} (hg : ∀ y, ContDiffAt ℝ 2 g y) (x v : E) :
    ∃ D : ℝ → ℝ,
      (∀ r, HasDerivAt (fun s : ℝ => g (x + s • v)) (D r) r) ∧
      HasDerivAt D (fderiv ℝ (fderiv ℝ g) x v v) 0 := by
  let p := fun s : ℝ => x + s • v
  have hp (s : ℝ) : HasDerivAt p v s := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
  refine ⟨fun r => fderiv ℝ g (p r) v, fun r =>
    ((hg _).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r (hp r), ?_⟩
  have hd := ((hg x).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp 0) (by simp [p])
  simpa only [Function.comp_apply, map_zero, add_zero] using
    hc.clm_apply (hasDerivAt_const (0 : ℝ) v)

private theorem barrier_second {u v : E → ℝ} {x : E} {δ c : ℝ}
    (hu : ∀ y, ContDiffAt ℝ 2 u y) (hv : ∀ y, ContDiffAt ℝ 2 v y)
    (hm : ∀ y, u y - v y - δ * (‖y‖ ^ 2 + c) ≤ u x - v x - δ * (‖x‖ ^ 2 + c)) (w : E) :
    fderiv ℝ (fderiv ℝ u) x w w - fderiv ℝ (fderiv ℝ v) x w w ≤ δ * (2 * ‖w‖ ^ 2) := by
  obtain ⟨D, hd, hd'⟩ := line_second hu x w
  obtain ⟨G, hg, hg'⟩ := line_second hv x w
  let p := fun s : ℝ => x + s • w
  have hp (s : ℝ) : HasDerivAt p w s := by
    simpa only [p, id_eq, one_smul] using ((hasDerivAt_id s).smul_const w).const_add x
  let d := fun s : ℝ => ⟪p s, w⟫ + ⟪w, p s⟫
  have hd₂ (s : ℝ) : HasDerivAt (fun r => ‖p r‖ ^ 2 + c) (d s) s := by
    simpa only [real_inner_self_eq_norm_sq, d] using ((hp s).inner ℝ (hp s)).add_const c
  have hd₂' : HasDerivAt d (2 * ‖w‖ ^ 2) 0 := by
    have h := hasDerivAt_const (0 : ℝ) w
    simpa only [d, two_mul, inner_zero_left, inner_zero_right, zero_add, add_zero,
      real_inner_self_eq_norm_sq] using
      (((hp 0).inner ℝ h).fun_add (h.inner ℝ (hp 0)))
  have h := (hd'.fun_sub hg').fun_sub (hd₂'.const_mul δ)
  refine sub_nonpos.mp (second_deriv_nonpos_at_max
    (f := fun r => u (p r) - v (p r) - δ * (‖p r‖ ^ 2 + c)) ?_ h ?_)
  · exact Eventually.of_forall fun r => ((hd r).fun_sub (hg r)).fun_sub ((hd₂ r).const_mul δ)
  · intro r
    simpa only [p, zero_smul, add_zero] using hm (p r)

end Lines

omit [DecidableEq n] in
private theorem positive_max {H : ℝ × EU → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn H (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, H (t,x) ≤ B - δ * ‖x‖ ^ 2)
    (hp : ∃ t ∈ Icc 0 T, ∃ x, 0 < H (t,x)) :
    ∃ t ∈ Icc 0 T, ∃ x, 0 < H (t,x) ∧ ∀ r ∈ Icc 0 T, ∀ y, H (r,y) ≤ H (t,x) := by
  let R := Real.sqrt (B / δ)
  have hball (t : ℝ) (ht : t ∈ Icc 0 T) (x : EU) (hx : 0 < H (t,x)) :
      x ∈ Metric.closedBall (0 : EU) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hδ, mul_comm]
    exact (sub_pos.mp (hx.trans_le (hb t ht x))).le
  obtain ⟨r, hr, y, hy⟩ := hp
  have hne : (r,y) ∈ Icc 0 T ×ˢ Metric.closedBall (0 : EU) R := ⟨hr, hball r hr y hy⟩
  obtain ⟨⟨t,x⟩, ht, hm⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : EU) R)).exists_isMaxOn
    ⟨(r,y), hne⟩ (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have hx := hy.trans_le (hm hne)
  refine ⟨t, ht.1, x, hx, ?_⟩
  intro s hs z
  by_cases hz : 0 < H (s,z)
  · exact hm (show (s,z) ∈ Icc 0 T ×ˢ Metric.closedBall (0 : EU) R from
      ⟨hs, hball s hs z hz⟩)
  · exact (le_of_not_gt hz).trans hx.le

private theorem no_max {u v : ℝ → EU → ℝ} {f : ℝ → EU → ℝ}
    (A : Matrix n n ℝ) (hA : A.PosDef)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hv : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdu : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t)
    (hdv : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 T) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (ht' : 0 < t) (x : EU)
    (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : (∑ i, 2 * ‖spdSqrtEquiv A hA (EuclideanSpace.basisFun n ℝ i)‖ ^ 2) < c)
    (hm : ∀ s ∈ Icc 0 T, ∀ y, u s y - v s y - δ * (‖y‖ ^ 2 + c * s) ≤
      u t x - v t x - δ * (‖x‖ ^ 2 + c * t)) : False := by
  have ht₀ : Icc (0 : ℝ) T ∈ 𝓝[<] t := by
    have h₀ : ∀ᶠ s in 𝓝[<] t, 0 < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht')
    have h₁ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    filter_upwards [h₀, h₁] with s hs hst using ⟨hs.le, hst.le.trans ht.2⟩
  have hb : HasDerivAt (fun s => δ * (‖x‖ ^ 2 + c * s)) (δ * c) t := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id t).const_mul c).const_add (‖x‖ ^ 2)).const_mul δ)
  have hd := (((hdu t ht x).fun_sub (hdv t ht x)).fun_sub
    hb.hasDerivWithinAt).mono_of_mem_nhdsWithin ht₀
  have hle := left_deriv_nonneg_at_max ht' hd
    (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩ x)
  rw [add_sub_add_right_eq_sub, sub_nonneg, ← spd_factorLap A hA, ← spd_factorLap A hA,
    factorLap, factorLap, ← Finset.sum_sub_distrib] at hle
  apply (mul_lt_mul_of_pos_left hc hδ).not_ge
  rw [Finset.mul_sum]
  exact hle.trans (Finset.sum_le_sum fun i _ => barrier_second (hu t ht) (hv t ht) (hm t ht) _)

/-- Whole-space comparison for classical solutions with the same forcing and
an upper bound on their difference. Only the closed time slab is used. -/
public theorem whole_heat_le {u v : ℝ → EU → ℝ} {f : ℝ → EU → ℝ}
    (A : Matrix n n ℝ) (hA : A.PosDef)
    (h₀ : ∀ x, u 0 x ≤ v 0 x)
    (hB : ∀ t ∈ Icc 0 T, ∀ x, u t x - v t x ≤ B)
    (hcu : ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) Q)
    (hcv : ContinuousOn (fun p : ParabolicPoint EU => v p.time p.space) Q)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hv : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdu : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t)
    (hdv : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  let a := ∑ i, 2 * ‖spdSqrtEquiv A hA (EuclideanSpace.basisFun n ℝ i)‖ ^ 2
  let c := a + 1
  have hc : a < c := lt_add_one _
  have hcp : 0 ≤ c := by unfold c a; positivity
  intro r hr y
  have ht : Tendsto (fun δ : ℝ => u r y - v r y - δ * (‖y‖ ^ 2 + c * r))
      (𝓝[>] 0) (𝓝 (u r y - v r y)) := by
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := u r y - v r y)).sub (hδ.mul_const (‖y‖ ^ 2 + c * r))
  apply sub_nonpos.mp
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  let H := fun p : ℝ × EU => u p.1 p.2 - v p.1 p.2 - δ * (‖p.2‖ ^ 2 + c * p.1)
  have hH : ContinuousOn H (Icc 0 T ×ˢ univ) := by
    have hp : Continuous (fun q : ℝ × EU => parabolicPoint q.1 q.2) :=
      (Metric.Snowflaking.continuous_toSnowflaking.comp continuous_fst).prodMk continuous_snd
    have hm : MapsTo (fun q : ℝ × EU => parabolicPoint q.1 q.2) (Icc 0 T ×ˢ univ) Q :=
      fun _ hx => hx
    exact ((hcu.sub hcv).comp hp.continuousOn hm).sub
      (continuous_const.mul ((continuous_snd.norm.pow 2).add
        (continuous_const.mul continuous_fst))).continuousOn
  have hbound (s : ℝ) (hs : s ∈ Icc 0 T) (z : EU) : H (s,z) ≤ B - δ * ‖z‖ ^ 2 :=
    sub_le_sub (hB s hs z) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hcp hs.1)) hδ.le)
  by_contra! hpos
  obtain ⟨t, ht, x, hx, hm⟩ := positive_max hδ hH hbound ⟨r,hr,y,hpos⟩
  have htp : 0 < t := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      exact False.elim (hx.not_ge (sub_nonpos.mpr
        ((sub_nonpos.mpr (h₀ x)).trans (mul_nonneg hδ.le
          (add_nonneg (sq_nonneg _) (mul_nonneg hcp le_rfl))))))
    · exact he
  exact no_max A hA hu hv hdu hdv t ht htp x δ hδ c hc hm

variable {α C : ℝ≥0}

omit [DecidableEq n] in
private theorem gauge_continuous {v : ℝ → EU → ℝ}
    (hv : IsParabolicC2On Q v) (h : eParabolicC2HolderGaugeOn α Q v ≤ C) :
    ContinuousOn (fun p : ParabolicPoint EU => v p.time p.space) Q := by
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith C (v t) := by
    have hd : Differentiable ℝ (v t) := fun x =>
      (hv.1 (parabolicPoint t x) ⟨ht,mem_univ _⟩).differentiableAt two_ne_zero
    apply lipschitzWith_of_nnNorm_fderiv_le hd
    intro x
    apply NNReal.coe_le_coe.mp
    simpa only [parabolicSpatialJet, parabolicPoint_time, parabolicPoint_space, coe_nnNorm,
      norm_iteratedFDeriv_one] using
      parabolicSpatialJet_norm_le h (j := 1) (by norm_num)
        (p := parabolicPoint t x) ⟨ht,mem_univ _⟩
  have hc : ContinuousOn (fun p : ℝ × EU => v p.1 p.2) (Icc 0 T ×ˢ univ) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ C
    · exact fun t ht => (hl t ht).lipschitzOnWith
    · exact fun x _ t ht =>
        (hv.2 (parabolicPoint t x) ⟨ht,mem_univ _⟩).continuousAt.continuousWithinAt
  exact hc.comp (continuous_parabolicPoint_time.prodMk continuous_snd).continuousOn
    (fun _ hp => hp)

omit [DecidableEq n] in
private theorem gauge_hessian {v : ℝ → EU → ℝ}
    (h : eParabolicC2HolderGaugeOn α Q v ≤ C) :
    (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (v t)) x‖ ≤ C) ∧
    HolderWith C α ((Q).domRestrict fun p => fderiv ℝ (fderiv ℝ (v p.time)) p.space) := by
  constructor
  · intro t ht x
    rw [← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv, LinearIsometryEquiv.norm_map]
    exact parabolicSpatialJet_norm_le h (j := 2) le_rfl (p := parabolicPoint t x) ⟨ht,mem_univ _⟩
  · intro p q
    simp only [Set.domRestrict, ← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
      (hessianCurryEquiv EU ℝ).isometry.edist_eq]
    exact parabolicSpatialJet_holderWith_restrict h p q

variable [Nonempty n]

/-- Quantitative Hölder estimate of the entire real Hessian, for any bounded
zero-data solution of a constant positive definite heat equation. The constant
depends linearly on the sup and Hölder bound of the right hand side. -/
public theorem whole_heat_hessian (ha : 0 < α) (hl : α < 1) (hT : 0 < T)
    (A : Matrix n n ℝ) (hA : A.PosDef) (u f : ℝ → EU → ℝ)
    (hz : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ B)
    (hc : ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) Q)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t)
    (hfn : ∀ t ∈ Icc 0 T, ∀ x, ‖f t x‖ ≤ C)
    (hfh : HolderWith C α ((Q).domRestrict fun p => f p.time p.space)) :
    (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤
      ↑(C * spdHeatPotentialSchauderConst A hA α 1 1 T)) ∧
    HolderWith (C * spdHeatPotentialSchauderConst A hA α 1 1 T) α
      ((Q).domRestrict fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  let K := C * spdHeatPotentialSchauderConst A hA α 1 1 T
  obtain ⟨v, vz, _, hv, hd, he⟩ := Perturbed.exists_perturbed_heat_closed
    (D := 0) A hA ha hl hT (fun _ _ => 0)
    (by simp) (fun i j p q => by simp [Set.domRestrict])
    (by simp [Perturbed.perturbationFactor]) f hfn hfh
  have he' : eParabolicC2HolderGaugeOn α Q v ≤ K := by
    simpa [K, Perturbed.perturbationFactor] using he
  have vb (t : ℝ) (ht : t ∈ Icc 0 T) (x : EU) : ‖v t x‖ ≤ K := by
    simpa only [parabolicSpatialJet, parabolicPoint_time, parabolicPoint_space,
      norm_iteratedFDeriv_zero] using
      parabolicSpatialJet_norm_le he' (j := 0) (by norm_num)
        (p := parabolicPoint t x) ⟨ht, mem_univ _⟩
  have vs (t : ℝ) (ht : t ∈ Icc 0 T) (x : EU) : ContDiffAt ℝ 2 (v t) x :=
    hv.1 (parabolicPoint t x) ⟨ht,mem_univ _⟩
  have vc := gauge_continuous hv he'
  have vt (t : ℝ) (ht : t ∈ Icc 0 T) (x : EU) :
      HasDerivWithinAt (fun r => v r x)
        (matrixLap A (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 T) t := by
    simpa only [add_zero] using (hd t ht x).hasDerivWithinAt (s := Icc 0 T)
  have eq (t : ℝ) (hr : t ∈ Icc 0 T) : u t = v t := by
    funext x
    apply le_antisymm
    · exact whole_heat_le (B := B + K) A hA (by simp [hz,vz]) (fun s h y =>
        (le_trans (le_abs_self _) (norm_sub_le (u s y) (v s y))).trans
          (add_le_add (hu s h y) (vb s h y))) hc vc hs vs ht vt t hr x
    · exact whole_heat_le (B := K + B) A hA (by simp [hz,vz]) (fun s h y =>
        (le_trans (le_abs_self _) (norm_sub_le (v s y) (u s y))).trans
          (add_le_add (vb s h y) (hu s h y))) vc hc vs hs vt ht t hr x
  obtain ⟨hb,hh⟩ := gauge_hessian he'
  constructor
  · intro t hr x
    rw [eq t hr]
    exact hb t hr x
  · intro p q
    simp only [Set.domRestrict, eq _ p.property.1, eq _ q.property.1]
    exact hh p q

end KAWA.Frozen
