module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Recovering the Hessian under a localized translation

With φ(y) = y + χ(y)a, the pullback w = u ∘ φ determines the two real
derivatives of u at φ(y) by a linear operation on the jet of w at y.
The operator depends smoothly on the translation parameter and on y.
-/

noncomputable section
namespace KAWA.LocalShift
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] (E →L[ℝ] ℝ)
local notation "J" => ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))

variable {χ : E → ℝ} {a y : E}

/-- The translation by `a`, weighted by a scalar cutoff. -/
@[expose] public def shift (χ : E → ℝ) (a y : E) := y + χ y • a

/-- The rank-one correction of the identity. On the open set
`1 + Dχ(y)a ≠ 0` this is the inverse of the spatial differential of `shift`. -/
@[expose] public def rankOne (χ : E → ℝ) (a y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (1 + fderiv ℝ χ y a)⁻¹ • (fderiv ℝ χ y).smulRight a

/-- Action on the pair of real derivatives, including the term from the
second derivative of the shift. -/
@[expose] public def recover (χ : E → ℝ) (a y : E) : J →L[ℝ] J :=
  let R := rankOne χ a y
  let T := (ContinuousLinearMap.compL ℝ E E ℝ).flip R
  let U := ((ContinuousLinearMap.compL ℝ E D D) T).comp
    ((ContinuousLinearMap.compL ℝ E E D).flip R)
  let L := (ContinuousLinearMap.apply ℝ ℝ (R a)).comp (ContinuousLinearMap.fst ℝ D H)
  (T.comp (ContinuousLinearMap.fst ℝ D H)).prod
    (U.comp (ContinuousLinearMap.snd ℝ D H - L.smulRight (fderiv ℝ (fderiv ℝ χ) y)))

/-- Explicit action on a vector. -/
public theorem rankOne_apply (χ : E → ℝ) (a y v : E) :
    rankOne χ a y v = v - ((1 + fderiv ℝ χ y a)⁻¹ * fderiv ℝ χ y v) • a := by
  simp only [rankOne, _root_.sub_apply, ContinuousLinearMap.id_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]

/-- Evaluation of the first derivative. -/
public theorem recover_fst (χ : E → ℝ) (a y : E) (p : J) (v : E) :
    (recover χ a y p).1 v = p.1 (rankOne χ a y v) := rfl

/-- Evaluation on two arbitrary directions, with no symmetry requirement
on the second component of the input. -/
public theorem recover_snd (χ : E → ℝ) (a y : E) (p : J) (v w : E) :
    (recover χ a y p).2 v w =
      p.2 (rankOne χ a y v) (rankOne χ a y w) -
        p.1 (rankOne χ a y a) *
          fderiv ℝ (fderiv ℝ χ) y (rankOne χ a y v) (rankOne χ a y w) := rfl

/-- The action at parameter zero is exactly the identity. -/
public theorem recover_zero (χ : E → ℝ) (y : E) :
    recover χ 0 y = ContinuousLinearMap.id ℝ J := by
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · ext v
    simp [recover_fst, rankOne_apply]
  · ext v w
    simp [recover_snd, rankOne_apply]

/-- Spatial derivative of the localized shift. -/
public theorem fderiv_shift_apply (hχ : DifferentiableAt ℝ χ y) (a v : E) :
    fderiv ℝ (shift χ a) y v = v + fderiv ℝ χ y v • a := by
  have h : HasFDerivAt (shift χ a)
      (ContinuousLinearMap.id ℝ E + (fderiv ℝ χ y).smulRight a) y :=
    (hasFDerivAt_id y).fun_add (hχ.hasFDerivAt.smul_const a)
  rw [h.fderiv]
  rfl

/-- The correction is a two-sided inverse, with no finite dimensionality
required for the linear algebra. -/
public theorem rankOne_inverse (hχ : DifferentiableAt ℝ χ y)
    (h : 1 + fderiv ℝ χ y a ≠ 0) (v : E) :
    fderiv ℝ (shift χ a) y (rankOne χ a y v) = v ∧
    rankOne χ a y (fderiv ℝ (shift χ a) y v) = v := by
  constructor
  · rw [fderiv_shift_apply hχ, rankOne_apply, map_sub, map_smul, smul_eq_mul]
    have e : fderiv ℝ χ y v - (1 + fderiv ℝ χ y a)⁻¹ * fderiv ℝ χ y v * fderiv ℝ χ y a =
        (1 + fderiv ℝ χ y a)⁻¹ * fderiv ℝ χ y v := by
      field_simp
      ring
    rw [e, sub_add_cancel]
  · rw [fderiv_shift_apply hχ, rankOne_apply, map_add, map_smul, smul_eq_mul]
    have e : (1 + fderiv ℝ χ y a)⁻¹ *
        (fderiv ℝ χ y v + fderiv ℝ χ y v * fderiv ℝ χ y a) = fderiv ℝ χ y v := by
      field_simp
    rw [e, add_sub_cancel_right]

private theorem shift_second (hχ : ContDiff ℝ ∞ χ) (a y v w : E) :
    fderiv ℝ (fderiv ℝ (shift χ a)) y v w = fderiv ℝ (fderiv ℝ χ) y v w • a := by
  let B := (ContinuousLinearMap.smulRightL ℝ E E).flip a
  have hd := (hχ.contDiffAt.fderiv_right (m := 1) (x₀ := y) (by simp)).differentiableAt_one
  have he : fderiv ℝ (shift χ a) =
      fun x => ContinuousLinearMap.id ℝ E + B (fderiv ℝ χ x) := by
    funext x
    ext z
    exact fderiv_shift_apply (hχ.differentiable (by simp) x) a z
  have hb := (B.hasFDerivAt.comp y hd.hasFDerivAt).const_add (ContinuousLinearMap.id ℝ E)
  simp only [Function.comp_apply] at hb
  rw [he, hb.fderiv]
  rfl

/-- Smoothness of the localized translation as a function of both variables. -/
public theorem contDiff_shift (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun p : E × E => shift χ p.1 p.2) :=
  contDiff_snd.add ((hχ.comp contDiff_snd).smul contDiff_fst)

private theorem comp_second {u : E → ℝ} {φ : E → E}
    (hu : ContDiffAt ℝ 2 u (φ y)) (hφ : ContDiffAt ℝ 2 φ y) (v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ φ)) y v w =
      fderiv ℝ (fderiv ℝ u) (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) +
      fderiv ℝ u (φ y) (fderiv ℝ (fderiv ℝ φ) y v w) := by
  have hd := hφ.differentiableAt (by norm_num)
  have h := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt.comp
    y hd.hasFDerivAt).clm_comp
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have he : fderiv ℝ (u ∘ φ) =ᶠ[𝓝 y] fun z => (fderiv ℝ u (φ z)).comp (fderiv ℝ φ z) := by
    filter_upwards [hφ.eventually (by simp), hφ.continuousAt.eventually
      (hu.eventually (by simp))] with z hz hz'
    exact fderiv_comp z (hz'.differentiableAt two_ne_zero) (hz.differentiableAt two_ne_zero)
  rw [(h.congr_of_eventuallyEq he).fderiv]
  exact add_comm _ _

/-- Invert the chain rule at a point. This includes the gradient correction
to the real Hessian, even in directions where the cutoff varies. -/
public theorem recover_comp (hχ : ContDiff ℝ ∞ χ)
    (h : 1 + fderiv ℝ χ y a ≠ 0) {u : E → ℝ} (hu : ContDiffAt ℝ 2 u (shift χ a y)) :
    recover χ a y
      (fderiv ℝ (u ∘ shift χ a) y, fderiv ℝ (fderiv ℝ (u ∘ shift χ a)) y) =
    (fderiv ℝ u (shift χ a y), fderiv ℝ (fderiv ℝ u) (shift χ a y)) := by
  have hφ : ContDiffAt ℝ 2 (shift χ a) y :=
    (contDiffAt_id.add ((hχ.contDiffAt.of_le (by simp)).smul contDiffAt_const))
  have hinv (v : E) := (rankOne_inverse (hχ.differentiable (by simp) y) h v).1
  have hgrad (v : E) :
      fderiv ℝ (u ∘ shift χ a) y (rankOne χ a y v) = fderiv ℝ u (shift χ a y) v := by
    rw [fderiv_comp y (hu.differentiableAt two_ne_zero) (hφ.differentiableAt two_ne_zero),
      ContinuousLinearMap.comp_apply, hinv]
  apply Prod.ext
  · ext v
    exact hgrad v
  · ext v w
    rw [recover_snd]
    dsimp only
    rw [comp_second hu hφ, hinv, hinv, shift_second hχ, map_smul, smul_eq_mul, hgrad]
    ring

section Smooth
variable [FiniteDimensional ℝ E]

/-- Smooth parameter dependence of the inverse derivative on its regular locus. -/
public theorem contDiffAt_rankOne (hχ : ContDiff ℝ ∞ χ)
    (h : 1 + fderiv ℝ χ y a ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : E × E => rankOne χ p.1 p.2) (a,y) := by
  have hd : ContDiffAt ℝ ∞ (fun p : E × E => fderiv ℝ χ p.2) (a,y) :=
    (hχ.contDiffAt.fderiv_right (m := ∞) (by simp)).comp _ contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun p : E × E => (1 + fderiv ℝ χ p.2 p.1)⁻¹) (a,y) :=
    (contDiffAt_const.add (hd.clm_apply contDiffAt_fst)).inv h
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  simp only [rankOne_apply]
  exact contDiffAt_const.sub ((ht.mul (hd.clm_apply contDiffAt_const)).smul contDiffAt_fst)

/-- The entire action on jets is smooth in the operator norm. -/
public theorem contDiffAt_recover (hχ : ContDiff ℝ ∞ χ)
    (h : 1 + fderiv ℝ χ y a ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : E × E => recover χ p.1 p.2) (a,y) := by
  have hd : ContDiffAt ℝ ∞ (fun p : E × E => fderiv ℝ (fderiv ℝ χ) p.2) (a,y) :=
    ((hχ.contDiffAt.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).comp _ contDiffAt_snd
  have hR := contDiffAt_rankOne hχ h
  have hR' (v : E) : ContDiffAt ℝ ∞
      (fun p : E × E => rankOne χ p.1 p.2 v) (a,y) :=
    hR.clm_apply contDiffAt_const
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro j
  rw [contDiffWithinAt_univ]
  have h₁ : ContDiffAt ℝ ∞ (fun p : E × E => (recover χ p.1 p.2 j).1) (a,y) := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    rw [contDiffWithinAt_univ]
    simp only [recover_fst]
    exact contDiffAt_const.clm_apply (hR' v)
  have h₂ : ContDiffAt ℝ ∞ (fun p : E × E => (recover χ p.1 p.2 j).2) (a,y) := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    rw [contDiffWithinAt_clm_apply]
    intro w
    rw [contDiffWithinAt_univ]
    simp only [recover_snd]
    exact ((contDiffAt_const.clm_apply (hR' v)).clm_apply (hR' w)).sub
      ((contDiffAt_const.clm_apply (hR.clm_apply contDiffAt_fst)).mul
        ((hd.clm_apply (hR' v)).clm_apply (hR' w)))
  exact h₁.prodMk h₂

end Smooth

/-- Outside the support of the cutoff there is no change of jet. -/
public theorem recover_of_notMem_tsupport (hy : y ∉ tsupport χ) (a : E) :
    recover χ a y = ContinuousLinearMap.id ℝ J := by
  have hg := fderiv_of_notMem_tsupport ℝ hy
  have hh := fderiv_of_notMem_tsupport ℝ
    (show y ∉ tsupport (fderiv ℝ χ) from fun h => hy (tsupport_fderiv_subset ℝ h))
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · ext v
    simp [recover_fst, rankOne_apply, hg]
  · ext v w
    simp [recover_snd, rankOne_apply, hg, hh]

/-- A single radius works for *all* base points, with the denominator
uniformly bounded away from zero. -/
public theorem exists_shift_radius (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y,
      1 / 2 < 1 + fderiv ℝ χ y a := by
  obtain ⟨B,hB,hb⟩ := hc.exists_bound_iteratedFDeriv hχ 1
  have h : 0 < B + 1 := by linarith
  refine ⟨(1 / 2) / (B + 1), div_pos (by norm_num) h, ?_⟩
  intro a ha y
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ h] at ha
  have hd : ‖fderiv ℝ χ y‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using hb 1 le_rfl y
  have hs : ‖fderiv ℝ χ y a‖ ≤ B * ‖a‖ :=
    ((fderiv ℝ χ y).le_opNorm a).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg a))
  by_cases ha' : a = 0
  · norm_num [ha']
  · rw [Real.norm_eq_abs] at hs
    nlinarith only [ha, norm_pos_iff.mpr ha', (neg_le_abs _).trans hs]

/-- Uniform smooth control of the coefficient perturbation. The parameter
radius is fixed before the order of differentiation. Mixed derivatives
in the parameter and spatial variables are taken in the operator norm. -/
public theorem exists_uniform_recover [FiniteDimensional ℝ E]
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ a ∈ Metric.closedBall (0 : E) r, ∀ y,
        1 / 2 < 1 + fderiv ℝ χ y a ∧
        ContDiffAt ℝ ∞ (fun p : E × E => recover χ p.1 p.2) (a,y)) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y,
        ‖iteratedFDeriv ℝ k (fun p : E × E =>
          recover χ p.1 p.2 - ContinuousLinearMap.id ℝ J) (a,y)‖ ≤ C := by
  obtain ⟨r,hr,h⟩ := exists_shift_radius hχ hc
  have hs (a : E) (ha : a ∈ Metric.closedBall (0 : E) r) (y : E) :
      ContDiffAt ℝ ∞ (fun p : E × E => recover χ p.1 p.2) (a,y) :=
    contDiffAt_recover hχ ((show (0 : ℝ) < 1 / 2 by norm_num).trans (h a ha y)).ne'
  refine ⟨r, hr, fun a ha y => ⟨h a ha y, hs a ha y⟩, ?_⟩
  intro k
  let F := fun p : E × E => recover χ p.1 p.2 - ContinuousLinearMap.id ℝ J
  have ht : tsupport F ⊆ univ ×ˢ tsupport χ := by
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport _))
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    by_contra hy
    exact hp (sub_eq_zero.mpr (recover_of_notMem_tsupport hy p.1))
  have hk : ContinuousOn (iteratedFDeriv ℝ k F)
      (Metric.closedBall (0 : E) r ×ˢ tsupport χ) := by
    intro p hp
    exact ((show ContDiffAt ℝ ∞ F p from
      (hs p.1 hp.1 p.2).sub contDiffAt_const).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : E) r).prod hc).exists_bound_of_continuousOn hk
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro a ha y
  by_cases hy : y ∈ tsupport χ
  · exact (hC (a,y) ⟨ha,hy⟩).trans (le_max_left _ _)
  · have he : (a,y) ∉ tsupport (iteratedFDeriv ℝ k F) :=
      fun hz => hy (ht (tsupport_iteratedFDeriv_subset k hz)).2
    change ‖iteratedFDeriv ℝ k F (a,y)‖ ≤ _
    rw [image_eq_zero_of_notMem_tsupport he, norm_zero]
    exact le_max_right _ _

private theorem small_lip {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r A B : ℝ} {F : E × E → G} (hr : 0 < r)
    (hf : ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y, ContDiffAt ℝ ∞ F (a,y))
    (hz : ∀ y, F (0,y) = 0)
    (ha : ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y, ‖iteratedFDeriv ℝ 1 F (a,y)‖ ≤ A)
    (hb : ∀ a ∈ Metric.closedBall (0 : E) r, ∀ y, ‖iteratedFDeriv ℝ 2 F (a,y)‖ ≤ B)
    (a : E) (ha' : a ∈ Metric.closedBall (0 : E) r) (x y : E) :
    ‖F (a,x)‖ ≤ A * ‖a‖ ∧ ‖F (a,x) - F (a,y)‖ ≤ B * ‖a‖ * ‖x-y‖ := by
  let U := Metric.closedBall (0 : E) r ×ˢ (univ : Set E)
  have hU : Convex ℝ U := (convex_closedBall _ _).prod (convex_univ)
  have h₀ : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr.le
  have hD : ∀ p ∈ U, DifferentiableAt ℝ F p :=
    fun p hp => (hf p.1 hp.1 p.2).differentiableAt (by simp)
  have hD₂ : ∀ p ∈ U, DifferentiableAt ℝ (fderiv ℝ F) p :=
    fun p hp => ((hf p.1 hp.1 p.2).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hn (z : E) : ‖(a,z) - ((0 : E),z)‖ = ‖a‖ := by
    simp [Prod.norm_def]
  constructor
  · have he : ∀ p ∈ U, ‖fderiv ℝ F p‖ ≤ A :=
      fun p hp => by simpa only [norm_iteratedFDeriv_one] using ha p.1 hp.1 p.2
    have hh := hU.norm_image_sub_le_of_norm_fderiv_le hD he
      (show ((0 : E),x) ∈ U from ⟨h₀, mem_univ _⟩) (show (a,x) ∈ U from ⟨ha',mem_univ _⟩)
    simpa only [hn, hz, sub_zero] using hh
  have he : ∀ p ∈ U, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ B := by
    intro p hp
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb p.1 hp.1 p.2
  let f := fun z : E => F (a,z) - F (0,z)
  have hd (z : E) : HasFDerivAt f
      ((fderiv ℝ F (a,z) - fderiv ℝ F (0,z)).comp (ContinuousLinearMap.inr ℝ E E)) z := by
    exact (((hD (a,z) ⟨ha',mem_univ _⟩).hasFDerivAt.comp z (hasFDerivAt_prodMk_right a z)).fun_sub
      ((hD (0,z) ⟨h₀,mem_univ _⟩).hasFDerivAt.comp z (hasFDerivAt_prodMk_right 0 z)))
  have hb' (z : E) (_ : z ∈ (univ : Set E)) : ‖fderiv ℝ f z‖ ≤ B * ‖a‖ := by
    have h := hU.norm_image_sub_le_of_norm_fderiv_le hD₂ he
      (show ((0 : E),z) ∈ U from ⟨h₀,mem_univ _⟩) (show (a,z) ∈ U from ⟨ha',mem_univ _⟩)
    rw [hn] at h
    rw [(hd z).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E E)).trans h)
  have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd z).differentiableAt) hb' (mem_univ y) (mem_univ x)
  simpa only [f,hz,sub_zero] using h

/-- First order smallness in the full bounded Lipschitz norm. This controls
the coefficient error, independently of the jets to which it is applied. -/
public theorem exists_recover_lipschitz [FiniteDimensional ℝ E]
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a ∈ Metric.closedBall (0 : E) r, ∀ x y,
      ‖recover χ a x - ContinuousLinearMap.id ℝ J‖ ≤ C * ‖a‖ ∧
      ‖recover χ a x - recover χ a y‖ ≤ C * ‖a‖ * ‖x-y‖ := by
  obtain ⟨r,hr,hs,hb⟩ := exists_uniform_recover hχ hc
  obtain ⟨A,hA,ha⟩ := hb 1
  obtain ⟨B,_,hb'⟩ := hb 2
  refine ⟨r,max A B,hr,hA.trans (le_max_left _ _),?_⟩
  intro a ha' x y
  obtain ⟨h₁,h₂⟩ := small_lip (F := fun p : E × E =>
    recover χ p.1 p.2 - ContinuousLinearMap.id ℝ J) hr
    (fun b h z => (hs b h z).2.sub contDiffAt_const)
    (fun z => by simp only [recover_zero, sub_self]) ha hb' a ha' x y
  rw [sub_sub_sub_cancel_right] at h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))⟩

end KAWA.LocalShift
