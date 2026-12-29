module

public import ShiftHessian
public import CutoffError
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform parameter-derivative bounds on the recovered jets

On a single parameter ball, every parameter derivative of both the value
and the Hölder difference quotient is bounded linearly in the jet bound
and the testing functional. The diagonal quotient has denominator zero
when the exponent is positive and is handled by the same estimate.
-/

noncomputable section
namespace KAWA.LocalShift
open Set Filter
open scoped ContDiff Topology NNReal
open DifferentialGeometry.Analysis.Schauder
open KAWA.Cutoff

variable {E G Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem partial_smooth {F : E → E → G} {a y : E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (a,y)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p : E × E =>
      iteratedFDeriv ℝ k (fun b => F b p.2) p.1) (a,y) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.contDiffAt.comp _ hf
  | succ k ih =>
    let f := fun p : E × E => fun b => iteratedFDeriv ℝ k (fun z => F z p.2) b
    have hc : ContDiffAt ℝ ∞ (Function.uncurry f) ((a,y),a) := by
      let g := fun p : (E × E) × E => (p.2,p.1.2)
      have hg : ContDiffAt ℝ ∞ g ((a,y),a) :=
        contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
      exact ContDiffAt.comp (f := g) ((a,y),a) ih hg
    have hd := ContDiffAt.fderiv (f := f) (g := Prod.fst) (x₀ := (a,y))
      (m := ∞) hc contDiffAt_fst (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) G).symm.contDiff
      |>.contDiffAt.comp _ hd

private theorem partial_controlled [FiniteDimensional ℝ E] {F : E → E → G}
    {r : ℝ} (x : E) (R : ℝ≥0)
    (hf : ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y, ContDiffAt ℝ ∞ (Function.uncurry F) (a,y))
    (k : ℕ) :
    ∃ L : ℝ≥0, ∀ a ∈ Metric.closedBall (0 : E) r, ∀ α : ℝ≥0, α ≤ 1 →
      Controlled α L (cylinder x R 1)
        (fun p => iteratedFDeriv ℝ k (fun b => F b p.space) a) := by
  let P := fun p : E × E => iteratedFDeriv ℝ k (fun b => F b p.2) p.1
  let S := Metric.closedBall (0 : E) r ×ˢ Metric.closedBall x (R : ℝ)
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcv : Convex ℝ S := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hp : ContDiffOn ℝ 1 P S := fun p h =>
    ((partial_smooth (hf _ h.1 p.2) k).of_le (by simp)).contDiffWithinAt
  obtain ⟨K,hK⟩ := hp.exists_lipschitzOnWith one_ne_zero hcv hs
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  let B : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  refine ⟨max (2 * B) K, ?_⟩
  intro a ha α hl
  let Q := cylinder x R 1
  let w := Q.domRestrict fun p => P (a,p.space)
  have hb (p : ParabolicPoint E) (h : p ∈ Q) : ‖P (a,p.space)‖ ≤ B :=
    (hD _ ⟨ha,h.2⟩).trans (le_max_left _ _)
  have hz : HolderWith (2 * B) 0 w := holderWith_zero_of_norm_le fun p => hb p p.2
  have hL : LipschitzWith K w := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have hd : dist (a,p.val.space) (a,q.val.space) = dist p.val.space q.val.space := by
      simp [Prod.dist_eq]
    apply (hK.dist_le_mul (a,p.val.space) ⟨ha,p.2.2⟩ (a,q.val.space) ⟨ha,q.2.2⟩).trans
    rw [hd]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) K.coe_nonneg
  exact ⟨fun p h => (hb p h).trans (NNReal.coe_le_coe.mpr
    ((show B ≤ 2 * B by rw [two_mul]; exact le_add_right le_rfl).trans (le_max_left _ _))),
    hz.of_le_of_le hL.holderWith (by positivity) hl⟩

private def testJet {k : ℕ} (l : Z →L[ℝ] ℝ) (v : Z)
    (T : E [×k]→L[ℝ] (Z →L[ℝ] Z)) : E [×k]→L[ℝ] ℝ :=
  (l.comp (ContinuousLinearMap.apply ℝ Z v)).compContinuousMultilinearMap T

private theorem testJet_norm {k : ℕ} (l : Z →L[ℝ] ℝ) (v : Z)
    (T : E [×k]→L[ℝ] (Z →L[ℝ] Z)) :
    ‖testJet l v T‖ ≤ ‖l‖ * ‖v‖ * ‖T‖ := by
  have h : ‖ContinuousLinearMap.apply ℝ Z v‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A => ?_
    exact (A.le_opNorm v).trans_eq (mul_comm _ _)
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _))

private theorem testJet_sub {k : ℕ} (l : Z →L[ℝ] ℝ) (v w : Z)
    (T S : E [×k]→L[ℝ] (Z →L[ℝ] Z)) :
    testJet l v T - testJet l w S = testJet l v (T-S) + testJet l (v-w) S := by
  ext z
  change l (T z v) - l (S z w) = l (T z v - S z v) + l (S z (v - w))
  rw [map_sub, map_sub, map_sub, sub_add_sub_cancel]

private theorem testJet_bounds {k : ℕ} {L C d : ℝ} (l : Z →L[ℝ] ℝ)
    {v w : Z} {T S : E [×k]→L[ℝ] (Z →L[ℝ] Z)}
    (hv : ‖v‖ ≤ C) (hvw : ‖v-w‖ ≤ C * d)
    (hT : ‖T‖ ≤ L) (hS : ‖S‖ ≤ L) (hTS : ‖T-S‖ ≤ L * d) :
    ‖testJet l v T‖ ≤ (2 * L * ‖l‖) * C ∧
    ‖testJet l v T - testJet l w S‖ ≤ ((2 * L * ‖l‖) * C) * d := by
  have hC := (norm_nonneg _).trans hv
  have hL := (norm_nonneg _).trans hT
  constructor
  · apply (testJet_norm _ _ _).trans
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg l)) hT
      (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg l) hL) hC]
  · rw [testJet_sub]
    apply (norm_add_le _ _).trans
    apply (add_le_add (testJet_norm _ _ _) (testJet_norm _ _ _)).trans
    apply (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg l)) hTS
        (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hvw (norm_nonneg l)) hS
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hvw)))).trans
    exact le_of_eq (by ring)

private theorem quotient_bound {k : ℕ} {a : E} {d M : ℝ} {f g : E → ℝ}
    (hf : ContDiffAt ℝ k f a) (hg : ContDiffAt ℝ k g a) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hb : ‖iteratedFDeriv ℝ k f a - iteratedFDeriv ℝ k g a‖ ≤ M * d) :
    ‖iteratedFDeriv ℝ k (fun b => (f b - g b) / d) a‖ ≤ M := by
  have he : (fun b => (f b - g b) / d) = d⁻¹ • (f - g) := by
    funext b
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he, iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ k (f-g) a from hf.sub hg), iteratedFDeriv_sub_apply hf hg,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd)]
  rcases hd.eq_or_lt with h | h
  · simp [← h, hM]
  · exact (inv_mul_le_iff₀ h).mpr (hb.trans_eq (mul_comm M d))

private theorem evaluated_control {k : ℕ} {a : E}
    {Q : Set (ParabolicPoint E)} {α C L : ℝ≥0}
    {F : E → E → Z →L[ℝ] Z} (hf : ∀ x, ContDiffAt ℝ ∞ (fun b => F b x) a)
    (hF : Controlled α L Q (fun p => iteratedFDeriv ℝ k (fun b => F b p.space) a))
    (l : Z →L[ℝ] ℝ) {W : ParabolicPoint E → Z} (hW : Controlled α C Q W)
    (p q : ↥Q) :
    let f := fun b (z : ↥Q) => l (F b z.val.space (W z.val))
    ‖iteratedFDeriv ℝ k (fun b => f b p) a‖ ≤ (2 * (L : ℝ) * ‖l‖) * C ∧
    ‖iteratedFDeriv ℝ k (fun b => (f b p - f b q) / dist p q ^ (α : ℝ)) a‖ ≤
      (2 * (L : ℝ) * ‖l‖) * C := by
  intro f
  let T := fun z : ↥Q => iteratedFDeriv ℝ k (fun b => F b z.val.space) a
  have ht (z : ↥Q) : iteratedFDeriv ℝ k (fun b => f b z) a = testJet l (W z.val) (T z) :=
    (l.comp (ContinuousLinearMap.apply ℝ Z (W z.val))).iteratedFDeriv_comp_left
      (hf z.val.space) (by simp)
  have hs (z : ↥Q) : ContDiffAt ℝ k (fun b => f b z) a :=
    (l.contDiff.contDiffAt.comp _ ((hf z.val.space).clm_apply contDiffAt_const)).of_le (by simp)
  have hW' : ‖W p.val - W q.val‖ ≤ C * dist p q ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    exact hW.2.dist_le p q
  have hT : ‖T p - T q‖ ≤ L * dist p q ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    exact hF.2.dist_le p q
  obtain ⟨h₁,h₂⟩ := testJet_bounds l (hW.1 p p.property) hW'
    (hF.1 p p.property) (hF.1 q q.property) hT
  rw [ht p]
  exact ⟨h₁, quotient_bound (hs p) (hs q) (by positivity) (by positivity)
    (by rw [ht p, ht q]; exact h₂)⟩

local notation "J" => ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))

/-- A single open neighbourhood works for all cylinder centres and radii,
jets, linear observations, exponents and orders. Each bound is linear in
both the jet bound and the observation norm. -/
public theorem exists_recover_control [FiniteDimensional ℝ E] {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ U ∈ 𝓝 (0 : E), IsOpen U ∧
      (∀ a ∈ U, ∀ y, 1 / 2 < 1 + fderiv ℝ χ y a) ∧
      (∀ a ∈ U, ∀ y : E, ∀ v : J, ∀ l : J →L[ℝ] ℝ,
        ContDiffAt ℝ ∞ (fun b => l (recover χ b y v)) a) ∧
      ∀ (x : E) (R : ℝ≥0) (k : ℕ), ∃ M : ℝ, 0 ≤ M ∧
        ∀ α : ℝ≥0, α ≤ 1 → ∀ {C : ℝ≥0} {W : ParabolicPoint E → J},
        Controlled α C (cylinder x R 1) W → ∀ (l : J →L[ℝ] ℝ) (a : E), a ∈ U →
        ∀ p q : ↥(cylinder x R 1),
          let f := fun b (z : ↥(cylinder x R 1)) => l (recover χ b z.val.space (W z.val))
          ‖iteratedFDeriv ℝ k (fun b => f b p) a‖ ≤ M * ‖l‖ * C ∧
          ‖iteratedFDeriv ℝ k (fun b => (f b p - f b q) / dist p q ^ (α : ℝ)) a‖ ≤
            M * ‖l‖ * C := by
  obtain ⟨r,hr,h,_⟩ := exists_uniform_recover hχ hc
  have hs (a : E) (ha : a ∈ Metric.ball (0 : E) r) (y : E) :
      ContDiffAt ℝ ∞ (fun b => recover χ b y) a := by
    exact (h a (Metric.ball_subset_closedBall ha) y).2.comp
      (f := fun b => (b,y)) a (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨Metric.ball 0 r, Metric.ball_mem_nhds _ hr, Metric.isOpen_ball,
    fun a ha y => (h a (Metric.ball_subset_closedBall ha) y).1, ?_, ?_⟩
  · intro a ha y v l
    exact l.contDiff.contDiffAt.comp _ ((hs a ha y).clm_apply contDiffAt_const)
  · intro x R k
    obtain ⟨L,hL⟩ := partial_controlled (F := recover χ) (r := r) x R
      (fun a ha y => (h a ha y).2) k
    refine ⟨2 * L, by positivity, ?_⟩
    intro α hα C W hw l a ha p q
    exact evaluated_control (F := recover χ) (hs a ha)
      (hL a (Metric.ball_subset_closedBall ha) α hα) l hw p q

end KAWA.LocalShift
