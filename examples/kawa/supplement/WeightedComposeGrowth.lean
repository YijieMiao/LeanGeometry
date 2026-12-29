module

public import WeightedCompose
import Mathlib.Tactic.Ring

/-!
# Retaining a common square-root bound under composition

For localization, L denotes the parabolic Lipschitz constant of the
gradient of the localized solution. The estimates here keep the factor
1 + √L common to all inputs. In particular the coefficient in front of
this factor for a smooth composite depends only on fixed data and the
sup bound for the arguments of the composite.
-/

public section
namespace KAWA.Cutoff
open Set
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {S : Set (ParabolicPoint E)} {α A D L : ℝ≥0}
    {f h : ParabolicPoint E → F} {g : ParabolicPoint E → G}

/-- Place a fixed bound into the common growth estimate. -/
theorem Controlled.to_sqrt (hf : Controlled α A S f) (L : ℝ≥0) :
    Controlled α (A*(1+NNReal.sqrt L)) S f :=
  hf.mono Subset.rfl (by rw [mul_add,mul_one]; exact le_add_of_nonneg_right zero_le)

/-- Only the maximum of the two coefficients enters a paired argument. -/
theorem Controlled.prodMk_sqrt (hf : Controlled α (A*(1+NNReal.sqrt L)) S f)
    (hg : Controlled α (D*(1+NNReal.sqrt L)) S g) :
    Controlled α (max A D * (1+NNReal.sqrt L)) S (fun p ↦ (f p,g p)) := by
  rw [max_mul]
  exact hf.prodMk hg

/-- Add two fields with the same dependence on L. -/
theorem Controlled.add_sqrt (hf : Controlled α (A*(1+NNReal.sqrt L)) S f)
    (hh : Controlled α (D*(1+NNReal.sqrt L)) S h) :
    Controlled α ((A+D)*(1+NNReal.sqrt L)) S (fun p ↦ f p + h p) := by
  rw [add_mul]
  exact hf.add hh

/-- Subtract two fields with the same dependence on L. -/
theorem Controlled.sub_sqrt (hf : Controlled α (A*(1+NNReal.sqrt L)) S f)
    (hh : Controlled α (D*(1+NNReal.sqrt L)) S h) :
    Controlled α ((A+D)*(1+NNReal.sqrt L)) S (fun p ↦ f p - h p) := by
  rw [add_mul]
  exact hf.sub hh

variable [NormedSpace ℝ F]

/-- Fixed linear maps act only on the coefficient in front of 1 + √L. -/
theorem Controlled.clm_sqrt [NormedSpace ℝ G]
    (hf : Controlled α (A*(1+NNReal.sqrt L)) S f) (P : F →L[ℝ] G) :
    Controlled α (‖P‖₊*A*(1+NNReal.sqrt L)) S (fun p ↦ P (f p)) := by
  rw [mul_assoc]
  exact hf.clm P

/-- Smooth composition on a fixed ball preserves square-root growth.
The bound for the output values is still uniform in A and L. -/
theorem exists_smooth_sqrt_control_with_sup [NormedSpace ℝ G] [FiniteDimensional ℝ F]
    (M : ℝ≥0) (P : F → G) (hP : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F} {α A L : ℝ≥0},
      (∀ p ∈ S, ‖f p‖ ≤ M) → Controlled α (A*(1+NNReal.sqrt L)) S f →
      (∀ p ∈ S, ‖P (f p)‖ ≤ K) ∧
      Controlled α (K*(1+A)*(1+NNReal.sqrt L)) S (fun p ↦ P (f p)) := by
  obtain ⟨K,hK⟩ := exists_smooth_control_with_sup (E := E) M P hP
  refine ⟨K,?_⟩
  intro S f α A L hm hf
  obtain ⟨h₁,h₂⟩ := hK hm hf
  refine ⟨h₁,h₂.mono Subset.rfl ?_⟩
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (le_add_of_nonneg_right zero_le) _) zero_le

/-- Half-Hölder version ready for the source in a parabolic estimate. -/
theorem exists_smooth_sqrt_control [NormedSpace ℝ G] [FiniteDimensional ℝ F]
    (M : ℝ≥0) (P : F → G) (hP : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F} {A L : ℝ≥0},
      (∀ p ∈ S, ‖f p‖ ≤ M) → Controlled (1/2) (A*(1+NNReal.sqrt L)) S f →
      Controlled (1/2) (K*(1+A)*(1+NNReal.sqrt L)) S (fun p ↦ P (f p)) := by
  obtain ⟨K,hK⟩ := exists_smooth_sqrt_control_with_sup (E := E) M P hP
  exact ⟨K,fun hm hf ↦ (hK hm hf).2⟩

/-- Normalize an affine upper bound inside a square root, including the
fixed correction from differentiating the cutoff. -/
theorem sqrt_affine_bound (M B a b L : ℝ≥0) :
    M + NNReal.sqrt (2*M*(a*L+b+B*M)) ≤
      (M + NNReal.sqrt (2*M*(a+b+B*M))) * (1+NNReal.sqrt L) := by
  rw [add_mul]
  refine add_le_add (by rw [mul_add,mul_one]; exact le_add_of_nonneg_right zero_le) ?_
  rw [NNReal.sqrt_le_iff_le_sq,mul_pow,NNReal.sq_sqrt,mul_assoc (2*M)]
  apply mul_le_mul_of_nonneg_left _ zero_le
  have ht : 1+L ≤ (1+NNReal.sqrt L)^2 := by
    rw [add_sq,NNReal.sq_sqrt,one_pow]
    exact add_le_add_left (le_add_of_nonneg_right zero_le) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (show 0 ≤ a+b+B*M from zero_le))
  rw [mul_add,mul_one,add_assoc (a*L),add_comm (a*L)]
  exact add_le_add (by rw [add_assoc]; exact le_add_of_nonneg_left zero_le)
    (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)) zero_le)

/-- From a bound aL + b on χ² f recover the uniform sup and the full
half-Hölder bound on χ f, with one prefactor chosen before L. -/
theorem half_weight_sqrt_control_affine (M B a b : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F}
      {χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖f p‖ ≤ M) → LipschitzOnWith B χ S →
      LipschitzOnWith (a*L+b) (fun p ↦ χ p ^ 2 • f p) S →
      (∀ p ∈ S, ‖χ p • f p‖ ≤ M) ∧
      Controlled (1/2) (A*(1+NNReal.sqrt L)) S (fun p ↦ χ p • f p) := by
  refine ⟨M + NNReal.sqrt (2*M*(a+b+B*M)),?_⟩
  intro S f χ L hc hf hχ hw
  refine ⟨fun p hp ↦ ?_,(half_weight_control hc hf hχ hw).mono Subset.rfl
    (sqrt_affine_bound M B a b L)⟩
  rw [norm_smul,Real.norm_of_nonneg (hc p hp).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc p hp).2).trans (hf p hp)

/-- Direct specialization for the Lipschitz constant L of χ² f. -/
theorem half_weight_sqrt_control (M B : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F}
      {χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖f p‖ ≤ M) → LipschitzOnWith B χ S →
      LipschitzOnWith L (fun p ↦ χ p ^ 2 • f p) S →
      (∀ p ∈ S, ‖χ p • f p‖ ≤ M) ∧
      Controlled (1/2) (A*(1+NNReal.sqrt L)) S (fun p ↦ χ p • f p) := by
  simpa only [one_mul,add_zero] using
    half_weight_sqrt_control_affine (E := E) (F := F) M B 1 0

end KAWA.Cutoff
