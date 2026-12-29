module

public import WholeHeat
public import CutoffError
import all WholeHeat
import LeanGeometry.Analysis.PDE.LogDetComparison
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Absorbing the principal error in a variable-coefficient heat equation

Auxiliary parabolic estimate for Tosatti, KAWA, Theorem 3.11, p. 23.
The smallness bound controls the fixed point on effective right hand sides
from PerturbedHeat. To transfer the estimate to an arbitrary classical
solution, apply a quadratic barrier with a single trace bound throughout
the slab. Thus the solution's Hessian need not have any a priori bound.
Clamping time to the last face allows a uniform constant on all short slabs.
-/

noncomputable section
namespace KAWA.Frozen
open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open KAWA.Cutoff KAWA.Perturbed

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {n : Type*} [Fintype n] [DecidableEq n] {T B : ℝ} {α C D : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ n
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) T) (univ : Set EU)
local notation "P" => parabolicCylinder (Icc (0 : ℝ) 1) (univ : Set EU)

private theorem variable_heat_le {u v : ℝ → EU → ℝ} {f : ℝ → EU → ℝ}
    (a : ℝ → EU → Matrix n n ℝ) (hA : ∀ t ∈ Icc 0 T, ∀ x, (a t x).PosDef)
    (L : n → ℝ≥0) (ha : ∀ t ∈ Icc 0 T, ∀ x i, a t x i i ≤ L i)
    (h₀ : ∀ x, u 0 x ≤ v 0 x)
    (hB : ∀ t ∈ Icc 0 T, ∀ x, u t x - v t x ≤ B)
    (hcu : ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) Q)
    (hcv : ContinuousOn (fun p : ParabolicPoint EU => v p.time p.space) Q)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hv : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdu : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
      (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t)
    (hdv : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => v r x)
      (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  let c := (∑ i, 2 * (L i : ℝ)) + 1
  have hcp : 0 ≤ c := by unfold c; positivity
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
  let A := a t x
  have hAx : A.PosDef := hA t ht x
  have hc : (∑ i, 2 * ‖spdSqrtEquiv A hAx (EuclideanSpace.basisFun n ℝ i)‖ ^ 2) < c := by
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (lt_add_one (∑ i, 2 * (L i : ℝ)))
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [spdSqrt_norm_sq A hAx, Matrix.inner_toEuclideanCLM]
    simpa [A, EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec] using ha t ht x i
  have ht₀ : Icc (0 : ℝ) T ∈ 𝓝[<] t := by
    have h₀ : ∀ᶠ s in 𝓝[<] t, 0 < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htp)
    have h₁ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    filter_upwards [h₀, h₁] with s hs hst using ⟨hs.le, hst.le.trans ht.2⟩
  have hb : HasDerivAt (fun s => δ * (‖x‖ ^ 2 + c * s)) (δ * c) t := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id t).const_mul c).const_add (‖x‖ ^ 2)).const_mul δ)
  have hd := (((hdu t ht x).fun_sub (hdv t ht x)).fun_sub
    hb.hasDerivWithinAt).mono_of_mem_nhdsWithin ht₀
  have hle := left_deriv_nonneg_at_max htp hd
    (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩ x)
  rw [add_sub_add_right_eq_sub, sub_nonneg, ← spd_factorLap (a t x) hAx, ← spd_factorLap (a t x) hAx,
    factorLap, factorLap, ← Finset.sum_sub_distrib] at hle
  apply (mul_lt_mul_of_pos_left hc hδ).not_ge
  rw [Finset.mul_sum]
  exact hle.trans (Finset.sum_le_sum fun i _ => barrier_second
    (δ := δ) (c := c*t) (x := x) (hu t ht) (hv t ht) (hm t ht) _)


omit [DecidableEq n] in
private theorem clamp_time (hT : 0 ≤ T) {f : ℝ → EU → ℝ}
    (hf : Controlled α C Q (fun p => f p.time p.space)) :
    Controlled α C P (fun p => f (min p.time T) p.space) := by
  let c : P → Q := fun p =>
    ⟨parabolicPoint (min p.val.time T) p.val.space,
      ⟨le_min p.property.1.1 hT, min_le_right _ _⟩, mem_univ _⟩
  constructor
  · intro p hp
    exact hf.1 _ (c ⟨p, hp⟩).property
  · intro p q
    refine hf.2.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint (min p.val.time T) p.val.space)
      (parabolicPoint (min q.val.time T) q.val.space) ≤ edist p.val q.val
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    rw [dist_parabolicPoint, hpq]
    refine max_le_max (Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)) le_rfl
    simpa using abs_min_sub_min_le_max p.val.time T q.val.time T

variable [Nonempty n]

/-- Real Hessian estimate for any bounded zero-data solution with a small
Hölder perturbation of the frozen principal matrix. Uniform for all positive
slab lengths at most one. No derivative bound is assumed. -/
public theorem whole_perturbed_hessian (ha : 0 < α) (hl : α < 1) (hT : 0 < T) (ht₁ : T ≤ 1)
    (A : Matrix n n ℝ) (hA : A.PosDef) (a : ℝ → EU → Matrix n n ℝ)
    (hap : ∀ t ∈ Icc 0 T, ∀ x, (a t x).PosDef)
    (hab : ∀ i j, Controlled α D Q (fun p => a p.time p.space i j - A i j))
    (hk : perturbationFactor A hA α D 1 < 1)
    (u f : ℝ → EU → ℝ) (hz : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ B)
    (hc : ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) Q)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x)
      (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (u t)) x) + f t x) (Icc 0 T) t)
    (hf : Controlled α C Q (fun p => f p.time p.space)) :
    Controlled α (C / (1 - perturbationFactor A hA α D 1) *
      spdHeatPotentialSchauderConst A hA α 1 1 1) Q
      (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  let K := C / (1 - perturbationFactor A hA α D 1) * spdHeatPotentialSchauderConst A hA α 1 1 1
  let b := fun t x => a (min t T) x - A
  have hb (i j : n) : Controlled α D P (fun p => b p.time p.space i j) :=
    clamp_time hT.le (f := fun t x => a t x i j - A i j) (hab i j)
  have hg := clamp_time hT.le (f := f) hf
  obtain ⟨v, vz, _, hv, hd, he⟩ := exists_perturbed_heat_closed
    A hA ha hl zero_lt_one b
    (fun t h x i j => (hb i j).1 (parabolicPoint t x) ⟨h,mem_univ _⟩)
    (fun i j => (hb i j).2) hk (fun t => f (min t T))
    (fun t h x => hg.1 (parabolicPoint t x) ⟨h,mem_univ _⟩) hg.2
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right ht₁
  have hsp : Q ⊆ P := fun _ hp => ⟨hsub hp.1,hp.2⟩
  have he' : eParabolicC2HolderGaugeOn α Q v ≤ K :=
    (eParabolicC2HolderGaugeOn_mono hsp α v).trans he
  have vb (t : ℝ) (h : t ∈ Icc 0 T) (x : EU) : ‖v t x‖ ≤ K := by
    simpa only [parabolicSpatialJet, parabolicPoint_time, parabolicPoint_space,
      norm_iteratedFDeriv_zero] using
      parabolicSpatialJet_norm_le he' (j := 0) (by norm_num)
        (p := parabolicPoint t x) ⟨h, mem_univ _⟩
  have vs (t : ℝ) (h : t ∈ Icc 0 T) (x : EU) : ContDiffAt ℝ 2 (v t) x :=
    hv.1 (parabolicPoint t x) ⟨hsub h,mem_univ _⟩
  have vc := (gauge_continuous hv he).mono hsp
  have vt (t : ℝ) (h : t ∈ Icc 0 T) (x : EU) :
      HasDerivWithinAt (fun r => v r x)
        (matrixLap (a t x) (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 T) t := by
    simpa only [b,min_eq_left h.2,add_sub_cancel] using
      (hd t (hsub h) x).hasDerivWithinAt (s := Icc 0 T)
  let L := fun i => ‖A i i‖₊ + D
  have hL (t : ℝ) (h : t ∈ Icc 0 T) (x : EU) (i : n) : a t x i i ≤ L i := by
    have hdiff : ‖a t x i i - A i i‖ ≤ D :=
      (hab i i).1 (parabolicPoint t x) ⟨h,mem_univ _⟩
    change a t x i i ≤ ‖A i i‖ + ↑D
    rw [add_comm]
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans hdiff) |>.trans
      (add_le_add le_rfl (le_abs_self _))
  have eq (t : ℝ) (hr : t ∈ Icc 0 T) : u t = v t := by
    funext x
    apply le_antisymm
    · exact variable_heat_le (B := B + K) a hap L hL (by simp [hz,vz]) (fun s h y =>
        (le_trans (le_abs_self _) (norm_sub_le (u s y) (v s y))).trans
          (add_le_add (hu s h y) (vb s h y))) hc vc hs vs ht vt t hr x
    · exact variable_heat_le (B := K + B) a hap L hL (by simp [hz,vz]) (fun s h y =>
        (le_trans (le_abs_self _) (norm_sub_le (v s y) (u s y))).trans
          (add_le_add (vb s h y) (hu s h y))) vc hc vs hs vt ht t hr x
  obtain ⟨hg₁,hg₂⟩ := gauge_hessian he'
  constructor
  · intro p hp
    dsimp only
    rw [eq _ hp.1]
    exact hg₁ _ hp.1 _
  · intro p q
    simp only [Set.domRestrict, eq _ p.property.1, eq _ q.property.1]
    exact hg₂ p q

end KAWA.Frozen
