module

public import WeightedGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth composition on a fixed range for a parabolic Hölder estimate

In the local metric equation the suprema of the data can be fixed
before estimating the Lipschitz constant of the localized gradient.
The Hölder bounds may depend on that constant. Keep the two kinds of
bounds independent, in particular when pairing several arguments
of a nonlinear source.
-/

public section
namespace KAWA.Cutoff
open Set
open scoped NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {S : Set (ParabolicPoint E)} {α B C D M N : ℝ≥0}
    {f h : ParabolicPoint E → F} {g : ParabolicPoint E → G}

/-- A bounded Lipschitz field has a uniform half-Hölder bound on any
subset, with no condition on its diameter. -/
theorem Controlled.of_lipschitz (hf : ∀ p ∈ S, ‖f p‖ ≤ M) (h : LipschitzOnWith B f S) :
    Controlled (1/2) (max (2*M) B) S f := by
  have h₀ : HolderWith (2*M) 0 (S.domRestrict f) := by
    intro p q
    rw [edist_dist,NNReal.coe_zero,ENNReal.rpow_zero,mul_one,ENNReal.ofReal_le_coe]
    rw [dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf _ p.property) (hf _ q.property))
  refine ⟨fun p hp ↦ (hf p hp).trans (NNReal.coe_le_coe.mpr ?_),
    h₀.of_le_of_le h.to_restrict.holderWith zero_le (by norm_num)⟩
  rw [two_mul]
  exact le_max_of_le_left (le_add_of_nonneg_right zero_le)

omit [NormedAddCommGroup E] in
/-- Pairing preserves the maximum of the two independent sup bounds. -/
theorem prod_sup (hf : ∀ p ∈ S, ‖f p‖ ≤ M) (hg : ∀ p ∈ S, ‖g p‖ ≤ N) :
    ∀ p ∈ S, ‖(f p,g p)‖ ≤ (max M N : ℝ≥0) := by
  intro p hp
  rw [Prod.norm_def,NNReal.coe_max]
  exact max_le_max (hf p hp) (hg p hp)

/-- The same maximum rule holds for the full Hölder bounds. -/
theorem Controlled.prodMk (hf : Controlled α C S f) (hg : Controlled α D S g) :
    Controlled α (max C D) S (fun p ↦ (f p,g p)) := by
  refine ⟨prod_sup hf.1 hg.1,?_⟩
  intro p q
  rw [Prod.edist_eq]
  exact max_le (hf.2.mono (le_max_left _ D) p q) (hg.2.mono (le_max_right C _) p q)

/-- Addition on the common set with no loss in the exponent. -/
theorem Controlled.add (hf : Controlled α C S f) (hh : Controlled α D S h) :
    Controlled α (C+D) S (fun p ↦ f p + h p) := by
  refine ⟨fun p hp ↦ ?_,hf.2.add hh.2⟩
  rw [NNReal.coe_add]
  exact (norm_add_le _ _).trans (add_le_add (hf.1 _ hp) (hh.1 _ hp))

/-- Subtraction with the sum of the two full Hölder bounds. -/
theorem Controlled.sub (hf : Controlled α C S f) (hh : Controlled α D S h) :
    Controlled α (C+D) S (fun p ↦ f p - h p) := by
  have hn : Controlled α D S (fun p ↦ -h p) := by
    refine ⟨fun p hp ↦ by simpa only [norm_neg] using hh.1 p hp,?_⟩
    intro p q
    rw [domRestrict_apply,domRestrict_apply,edist_neg_neg]
    exact hh.2 p q
  simp_rw [sub_eq_add_neg]
  exact hf.add hn

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Apply a fixed real continuous linear map to an entire controlled field. -/
theorem Controlled.clm (hf : Controlled α C S f) (A : F →L[ℝ] G) :
    Controlled α (‖A‖₊*C) S (fun p ↦ A (f p)) := by
  constructor
  · intro p hp
    rw [NNReal.coe_mul,coe_nnNorm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.1 p hp) (norm_nonneg _))
  · intro p q
    rw [ENNReal.coe_mul,mul_assoc]
    exact (A.lipschitzWith _ _).trans (mul_le_mul_right (hf.2 p q) _)

/-- The same K bounds all values on the fixed ball and controls Hölder
increments by K times the input Hölder bound. It may be chosen before
the input field, its domain, its Hölder exponent or its Hölder constant. -/
theorem exists_smooth_control_with_sup [FiniteDimensional ℝ F]
    (M : ℝ≥0) (P : F → G) (hP : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F} {α C : ℝ≥0},
      (∀ p ∈ S, ‖f p‖ ≤ M) → Controlled α C S f →
      (∀ p ∈ S, ‖P (f p)‖ ≤ K) ∧ Controlled α (K*(1+C)) S (fun p ↦ P (f p)) := by
  have hk := isCompact_closedBall (0 : F) (M : ℝ)
  obtain ⟨L,hL⟩ := hP.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hk
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hP.continuousOn
  let K := max (Real.toNNReal D) L
  refine ⟨K,?_⟩
  intro S f α C hM hf
  have hm : MapsTo f S (Metric.closedBall 0 (M : ℝ)) := by
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hM p hp
  have hb (p) (hp : p ∈ S) : ‖P (f p)‖ ≤ K := (hD _ (hm hp)).trans
    (Real.le_coe_toNNReal D |>.trans (NNReal.coe_le_coe.mpr (le_max_left _ L)))
  refine ⟨hb,fun p hp ↦ (hb p hp).trans (NNReal.coe_le_coe.mpr ?_),?_⟩
  · rw [mul_add,mul_one]
    exact le_add_of_nonneg_right zero_le
  · have hh : HolderWith (L*C) α (S.domRestrict (fun p ↦ P (f p))) := by
      intro p q
      rw [ENNReal.coe_mul,mul_assoc]
      exact (hL (hm p.property) (hm q.property)).trans (mul_le_mul_right (hf.2 p q) _)
    exact hh.mono (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le)
      zero_le zero_le)

/-- Smooth postcomposition at exponent one half with a prefactor fixed
by P and the sup bound M. In particular no hypothesis P(0) = 0 is needed. -/
theorem exists_smooth_control [FiniteDimensional ℝ F]
    (M : ℝ≥0) (P : F → G) (hP : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F} {C : ℝ≥0},
      (∀ p ∈ S, ‖f p‖ ≤ M) → Controlled (1/2) C S f →
      Controlled (1/2) (K*(1+C)) S (fun p ↦ P (f p)) := by
  obtain ⟨K,hK⟩ := exists_smooth_control_with_sup (E := E) M P hP
  exact ⟨K,fun hm hf ↦ (hK hm hf).2⟩

end KAWA.Cutoff
