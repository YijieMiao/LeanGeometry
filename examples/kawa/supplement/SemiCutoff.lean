module

public import WeightedCompose
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform spatial and delayed cutoffs for the semilinear estimate

The time profile is constant one for the spatial version and a smooth
transition on [0,b] for the delayed version. All translated space-time
jets have bounds determined on a single compact cylinder at the origin.
-/

noncomputable section
namespace KAWA.Cutoff
open Set Filter
open scoped NNReal Topology ContDiff
open DifferentialGeometry.Analysis.Schauder

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {r R : ℝ≥0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem parabolic_shift_dist {x : E} {p q : ParabolicPoint E}
    (hp : p.time ∈ Icc (0 : ℝ) 1) (hq : q.time ∈ Icc (0 : ℝ) 1) :
    dist (p.time,p.space-x) (q.time,q.space-x) ≤ dist p q := by
  have h : dist p q =
      max (|p.time - q.time| ^ (1 / 2 : ℝ)) (dist p.space q.space) := by
    simpa only [parabolicPoint_time_space] using
      dist_parabolicPoint p.time q.time p.space q.space
  rw [h, Prod.dist_eq, Real.dist_eq, dist_sub_right, ← Real.sqrt_eq_rpow]
  refine max_le_max (Real.le_sqrt_self_iff.mpr ?_) le_rfl
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hq.1).trans hp.2,(sub_le_self _ hp.1).trans hq.2⟩

private theorem shifted_bound (R : ℝ≥0) (f : ℝ × E → F) (hf : ContDiff ℝ 1 f) :
    ∃ B : ℝ≥0, ∀ (x : E) (T L : ℝ≥0), T ≤ 1 → B ≤ L →
      Controlled (1/2) L (cylinder x R T) (fun p => f (p.time,p.space-x)) ∧
      LipschitzOnWith L (fun p => f (p.time,p.space-x)) (cylinder x R T) := by
  let S := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E) (R : ℝ)
  have hk : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_closedBall _ _)) hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max (2 * Real.toNNReal B) K,?_⟩
  intro x T L hT hL
  have mem (p) (hp : p ∈ cylinder x R T) : (p.time,p.space-x) ∈ S := by
    refine ⟨⟨hp.1.1,hp.1.2.trans (by exact_mod_cast hT)⟩,?_⟩
    change p.space - x ∈ Metric.closedBall (0 : E) (R : ℝ)
    rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact Metric.mem_closedBall.mp hp.2
  have hl : LipschitzOnWith K (fun p => f (p.time,p.space-x)) (cylinder x R T) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    exact (hK.dist_le_mul _ (mem p hp) _ (mem q hq)).trans
      (mul_le_mul_of_nonneg_left (parabolic_shift_dist (mem p hp).1 (mem q hq).1) K.coe_nonneg)
  have hb (p) (hp : p ∈ cylinder x R T) : ‖f (p.time,p.space-x)‖ ≤ Real.toNNReal B :=
    (hB _ (mem p hp)).trans (Real.le_coe_toNNReal _)
  exact ⟨(Controlled.of_lipschitz hb hl).mono Subset.rfl hL,
    hl.weaken ((le_max_right _ _).trans hL)⟩

private theorem temporal_profile (b : ℝ≥0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc (0 : ℝ) 1) ∧
      (b = 0 → ∀ t, θ t = θ 0) ∧ (0 < b → θ 0 = 0) ∧
      ∀ t : ℝ, b ≤ t → θ t = 1 := by
  rcases eq_or_lt_of_le (show 0 ≤ b by positivity) with h|h
  · exact ⟨fun _ => 1,contDiff_const,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => rfl,
      fun h' => False.elim (h'.ne h),fun _ _ => rfl⟩
  · refine ⟨fun t => Real.smoothTransition (t / b),
      Real.smoothTransition.contDiff.comp (contDiff_id.div_const _),
      fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
      fun h' => False.elim (h.ne h'.symm),fun _ => by simp,?_⟩
    exact fun t ht => Real.smoothTransition.one_of_one_le
      ((one_le_div (show 0 < (b : ℝ) from h)).mpr ht)

/-- A single cutoff bound works for all centres and all time lengths at
most one. The choice b = 0 gives a spatial cutoff. For b > 0 the cutoff
vanishes on the initial face and becomes one near the smaller closed ball
from time b onward. The witnesses χ and c are smooth jointly in ordinary
space and time, and c is the actual time derivative of χ. -/
public theorem exists_semi_cutoff (h : r < R) (b : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ x : E, ∃ χ c : ℝ → E → ℝ,
      ContDiff ℝ ∞ (Function.uncurry χ) ∧ ContDiff ℝ ∞ (Function.uncurry c) ∧
      (∀ t, ContDiff ℝ ∞ (χ t)) ∧
      (∀ t y, HasDerivAt (fun s => χ s y) (c t y) t) ∧
      (∀ t, tsupport (χ t) ⊆ Metric.ball x (R : ℝ)) ∧
      (∀ t y, χ t y ∈ Icc (0 : ℝ) 1) ∧
      (b = 0 → ∀ t, χ t = χ 0) ∧ (0 < b → χ 0 = 0) ∧
      (∀ t : ℝ, b ≤ t → ∀ y ∈ Metric.closedBall x (r : ℝ), χ t =ᶠ[𝓝 y] 1) ∧
      ∀ T : ℝ≥0, T ≤ 1 →
        (Controlled (1/2) B (cylinder x R T) (fun p => χ p.time p.space) ∧
          LipschitzOnWith B (fun p => χ p.time p.space) (cylinder x R T)) ∧
        (Controlled (1/2) B (cylinder x R T) (fun p => c p.time p.space) ∧
          LipschitzOnWith B (fun p => c p.time p.space) (cylinder x R T)) ∧
        (Controlled (1/2) B (cylinder x R T) (fun p => fderiv ℝ (χ p.time) p.space) ∧
          LipschitzOnWith B (fun p => fderiv ℝ (χ p.time) p.space) (cylinder x R T)) ∧
        (Controlled (1/2) B (cylinder x R T) (fun p => fderiv ℝ (fderiv ℝ (χ p.time)) p.space) ∧
          LipschitzOnWith B (fun p => fderiv ℝ (fderiv ℝ (χ p.time)) p.space)
            (cylinder x R T)) := by
  obtain ⟨θ,hθ,hθb,hθc,hθ₀,hθ₁⟩ := temporal_profile b
  have hθ' := (contDiff_infty_iff_deriv.mp hθ).2
  obtain ⟨d,hrd,hd⟩ := exists_between h
  obtain ⟨s,hds,hs⟩ := exists_between hd
  let η : ContDiffBump (0 : E) := ⟨d,s,lt_of_le_of_lt r.coe_nonneg hrd,hds⟩
  have he : ContDiff ℝ ∞ (η : E → ℝ) := η.contDiff
  have hd₁ : ContDiff ℝ ∞ (fderiv ℝ (η : E → ℝ)) := he.fderiv_right (by simp)
  have hd₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (η : E → ℝ))) :=
    hd₁.fderiv_right (by simp)
  have ht : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  obtain ⟨B₀,h₀⟩ := shifted_bound R (fun p : ℝ × E => θ p.1 * η p.2)
    ((ht.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd))
  obtain ⟨B₁,h₁⟩ := shifted_bound R (fun p : ℝ × E => deriv θ p.1 * η p.2)
    (((hθ'.of_le (by simp)).comp contDiff_fst).mul (η.contDiff.comp contDiff_snd))
  obtain ⟨B₂,h₂⟩ := shifted_bound R (fun p : ℝ × E => θ p.1 • fderiv ℝ (η : E → ℝ) p.2)
    ((ht.comp contDiff_fst).smul ((hd₁.of_le (by simp)).comp contDiff_snd))
  obtain ⟨B₃,h₃⟩ := shifted_bound R (fun p : ℝ × E => θ p.1 •
      fderiv ℝ (fderiv ℝ (η : E → ℝ)) p.2)
    ((ht.comp contDiff_fst).smul ((hd₂.of_le (by simp)).comp contDiff_snd))
  let B := max (max B₀ B₁) (max B₂ B₃)
  refine ⟨B,?_⟩
  intro x
  let χ := fun (t : ℝ) (y : E) => θ t * η (y - x)
  let c := fun (t : ℝ) (y : E) => deriv θ t * η (y - x)
  have hη : ContDiff ℝ ∞ (fun p : ℝ × E => η (p.2-x)) :=
    η.contDiff.comp (contDiff_snd.sub contDiff_const)
  refine ⟨χ,c,(hθ.comp contDiff_fst).mul hη,(hθ'.comp contDiff_fst).mul hη,
    fun _ => contDiff_const.mul (η.contDiff.comp (contDiff_id.sub contDiff_const)),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun t y => ((ht.differentiable one_ne_zero t).hasDerivAt).mul_const _
  · intro t
    refine Subset.trans (show tsupport (χ t) ⊆ Metric.closedBall x (s : ℝ) from ?_)
      (Metric.closedBall_subset_ball (show (s : ℝ) < R from hs))
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    by_contra hys
    have hdist : (s : ℝ) ≤ dist (y-x) 0 := by
      rw [dist_zero_right,← dist_eq_norm]
      exact (lt_of_not_ge (mt Metric.mem_closedBall.mpr hys)).le
    apply hy
    change θ t * η (y-x) = 0
    rw [η.zero_of_le_dist hdist,mul_zero]
  · exact fun t y => ⟨mul_nonneg (hθb t).1 η.nonneg,
      (mul_le_of_le_one_left η.nonneg (hθb t).2).trans η.le_one⟩
  · intro hb t
    funext y
    simp only [χ,hθc hb t]
  · intro hb
    funext y
    simp [χ,hθ₀ hb]
  · intro t ht' y hy
    have hmem := Metric.closedBall_subset_ball (show (r : ℝ) < d from hrd) hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
    have hz' : z - x ∈ Metric.closedBall (0 : E) (d : ℝ) := by
      rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).le
    change θ t * η (z-x) = 1
    rw [hθ₁ _ ht',η.one_of_mem_closedBall hz',one_mul]
  · intro T hT
    have eq (t) : fderiv ℝ (χ t) = fun y => θ t • fderiv ℝ (η : E → ℝ) (y-x) := by
      change fderiv ℝ (θ t • fun y => η (y-x)) = _
      rw [fderiv_const_smul_field]
      funext y
      exact congrArg (fun L : E →L[ℝ] ℝ => θ t • L) (fderiv_comp_sub x)
    have eq' (t y) : fderiv ℝ (fderiv ℝ (χ t)) y =
        θ t • fderiv ℝ (fderiv ℝ (η : E → ℝ)) (y-x) := by
      rw [eq t]
      change fderiv ℝ (θ t • fun z => fderiv ℝ (η : E → ℝ) (z-x)) y = _
      rw [fderiv_const_smul_field]
      exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => θ t • L) (fderiv_comp_sub x)
    refine ⟨h₀ x T B hT ((le_max_left _ _).trans (le_max_left _ _)),
      h₁ x T B hT ((le_max_right _ _).trans (le_max_left _ _)),?_,?_⟩
    · simp only [eq]
      exact h₂ x T B hT ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [eq']
      exact h₃ x T B hT ((le_max_right _ _).trans (le_max_right _ _))

end KAWA.Cutoff
