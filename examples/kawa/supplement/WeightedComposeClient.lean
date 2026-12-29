module

public import WeightedComposeSource
import Mathlib.Util.AssertNoSorry

/-!
# Independent type tests and a nonlinear source on a parabolic set
-/

public section
namespace KAWA.WeightedComposeClient
open Cutoff Set
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedAddCommGroup H]
    {α A B C D L M N : ℝ≥0} {S : Set (ParabolicPoint E)}
    {u v : ParabolicPoint E → F} {w : ParabolicPoint E → G}

example (hu : ∀ p ∈ S, ‖u p‖ ≤ M) (hl : LipschitzOnWith B u S) :
    Controlled (1/2) (max (2*M) B) S u := Controlled.of_lipschitz hu hl

example (hu : ∀ p ∈ S, ‖u p‖ ≤ M) (hw : ∀ p ∈ S, ‖w p‖ ≤ N) :
    ∀ p ∈ S, ‖(u p,w p)‖ ≤ (max M N : ℝ≥0) := prod_sup hu hw

example (hu : Controlled α C S u) (hw : Controlled α D S w) :
    Controlled α (max C D) S (fun p ↦ (u p,w p)) := hu.prodMk hw

example (hu : Controlled α C S u) (hv : Controlled α D S v) :
    Controlled α (C+D) S (fun p ↦ u p + v p) := hu.add hv

example (hu : Controlled α C S u) (hv : Controlled α D S v) :
    Controlled α (C+D) S (fun p ↦ u p - v p) := hu.sub hv

example (hu : Controlled α A S u) (L : ℝ≥0) :
    Controlled α (A*(1+NNReal.sqrt L)) S u := hu.to_sqrt L

example (hu : Controlled α (A*(1+NNReal.sqrt L)) S u)
    (hw : Controlled α (D*(1+NNReal.sqrt L)) S w) :
    Controlled α (max A D * (1+NNReal.sqrt L)) S (fun p ↦ (u p,w p)) := hu.prodMk_sqrt hw

example (hu : Controlled α (A*(1+NNReal.sqrt L)) S u)
    (hv : Controlled α (D*(1+NNReal.sqrt L)) S v) :
    Controlled α ((A+D)*(1+NNReal.sqrt L)) S (fun p ↦ u p + v p) := hu.add_sqrt hv

example (hu : Controlled α (A*(1+NNReal.sqrt L)) S u)
    (hv : Controlled α (D*(1+NNReal.sqrt L)) S v) :
    Controlled α ((A+D)*(1+NNReal.sqrt L)) S (fun p ↦ u p - v p) := hu.sub_sqrt hv

example (M B a b L : ℝ≥0) :
    M + NNReal.sqrt (2*M*(a*L+b+B*M)) ≤
      (M+NNReal.sqrt (2*M*(a+b+B*M))) * (1+NNReal.sqrt L) :=
  sqrt_affine_bound M B a b L

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

example (hu : Controlled α C S u) (P : F →L[ℝ] G) :
    Controlled α (‖P‖₊*C) S (fun p ↦ P (u p)) := hu.clm P

example (hu : Controlled α (A*(1+NNReal.sqrt L)) S u) (P : F →L[ℝ] G) :
    Controlled α (‖P‖₊*A*(1+NNReal.sqrt L)) S (fun p ↦ P (u p)) := hu.clm_sqrt P

example (M B a b : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F}
      {χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) → (∀ p ∈ S, ‖u p‖ ≤ M) →
      LipschitzOnWith B χ S → LipschitzOnWith (a*L+b) (fun p ↦ χ p ^ 2 • u p) S →
      (∀ p ∈ S, ‖χ p • u p‖ ≤ M) ∧
      Controlled (1/2) (A*(1+NNReal.sqrt L)) S (fun p ↦ χ p • u p) :=
  half_weight_sqrt_control_affine M B a b

example (M B : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F}
      {χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) → (∀ p ∈ S, ‖u p‖ ≤ M) →
      LipschitzOnWith B χ S → LipschitzOnWith L (fun p ↦ χ p ^ 2 • u p) S →
      (∀ p ∈ S, ‖χ p • u p‖ ≤ M) ∧
      Controlled (1/2) (A*(1+NNReal.sqrt L)) S (fun p ↦ χ p • u p) :=
  half_weight_sqrt_control M B

variable [FiniteDimensional ℝ F]

example (M : ℝ≥0) (P : F → G) (hp : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F} {α C : ℝ≥0},
      (∀ p ∈ S, ‖u p‖ ≤ M) → Controlled α C S u → (∀ p ∈ S, ‖P (u p)‖ ≤ K) ∧
      Controlled α (K*(1+C)) S (fun p ↦ P (u p)) :=
  exists_smooth_control_with_sup M P hp

example (M : ℝ≥0) (P : F → G) (hp : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F} {C : ℝ≥0},
      (∀ p ∈ S, ‖u p‖ ≤ M) → Controlled (1/2) C S u →
      Controlled (1/2) (K*(1+C)) S (fun p ↦ P (u p)) :=
  exists_smooth_control M P hp

example (M : ℝ≥0) (P : F → G) (hp : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F} {α A L : ℝ≥0},
      (∀ p ∈ S, ‖u p‖ ≤ M) → Controlled α (A*(1+NNReal.sqrt L)) S u →
      (∀ p ∈ S, ‖P (u p)‖ ≤ K) ∧
      Controlled α (K*(1+A)*(1+NNReal.sqrt L)) S (fun p ↦ P (u p)) :=
  exists_smooth_sqrt_control_with_sup M P hp

example (M : ℝ≥0) (P : F → G) (hp : ContDiffOn ℝ 1 P (Metric.closedBall 0 (M : ℝ))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F} {A L : ℝ≥0},
      (∀ p ∈ S, ‖u p‖ ≤ M) → Controlled (1/2) (A*(1+NNReal.sqrt L)) S u →
      Controlled (1/2) (K*(1+A)*(1+NNReal.sqrt L)) S (fun p ↦ P (u p)) :=
  exists_smooth_sqrt_control M P hp

variable [FiniteDimensional ℝ G] [NormedSpace ℝ H]

example (M N D B a b : ℝ≥0) (P : F × G → H)
    (hp : ContDiffOn ℝ 1 P (Metric.closedBall 0 (max M N : ℝ≥0))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F}
      {w : ParabolicPoint E → G} {χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, ‖u p‖ ≤ M) → Controlled (1/2) (D*(1+NNReal.sqrt L)) S u →
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) → (∀ p ∈ S, ‖w p‖ ≤ N) →
      LipschitzOnWith B χ S → LipschitzOnWith (a*L+b) (fun p ↦ χ p ^ 2 • w p) S →
      Controlled (1/2) (K*(1+NNReal.sqrt L)) S (fun p ↦ P (u p,χ p • w p)) :=
  exists_weighted_smooth_control M N D B a b P hp

example [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M N D B : ℝ≥0) (P : F × (E →L[ℝ] G) → H)
    (hp : ContDiffOn ℝ 1 P (Metric.closedBall 0 (max M N : ℝ≥0))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {u : ParabolicPoint E → F}
      {w : ℝ → E → G} {χ : ℝ → E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, ‖u p‖ ≤ M) → Controlled (1/2) (D*(1+NNReal.sqrt L)) S u →
      (∀ p ∈ S, DifferentiableAt ℝ (χ p.time) p.space ∧
        DifferentiableAt ℝ (w p.time) p.space) →
      (∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B) →
      (∀ p ∈ S, ‖w p.time p.space‖ ≤ N) →
      (∀ p ∈ S, ‖fderiv ℝ (w p.time) p.space‖ ≤ N) →
      LipschitzOnWith B (fun p ↦ χ p.time p.space) S →
      LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S →
      LipschitzOnWith N (fun p ↦ w p.time p.space) S →
      LipschitzOnWith L (fun p ↦ fderiv ℝ (fun z ↦ χ p.time z ^ 2 • w p.time z) p.space) S →
      Controlled (1/2) (K*(1+NNReal.sqrt L)) S
        (fun p ↦ P (u p,χ p.time p.space • fderiv ℝ (w p.time) p.space)) :=
  exists_cutoff_gradient_source M N D B P hp

/-- Direct two-variable polynomial test. The first component is independent
of the weighted term. The constant also absorbs the additive offset. -/
example (M N B D : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {c d χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, ‖c p‖ ≤ M) → LipschitzOnWith D c S →
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) → (∀ p ∈ S, ‖d p‖ ≤ N) →
      LipschitzOnWith B χ S → LipschitzOnWith L (fun p ↦ χ p ^ 2 • d p) S →
      Controlled (1/2) (K*(1+NNReal.sqrt L)) S
        (fun p ↦ 1 + c p * (χ p)^2 * (d p)^2) := by
  let P := fun q : ℝ × ℝ ↦ 1 + q.1 * q.2^2
  have hp : ContDiff ℝ 1 P := by unfold P; fun_prop
  obtain ⟨K,hK⟩ := exists_weighted_smooth_control (E := E)
    M N (max (2*M) D) B 1 0 P hp.contDiffOn
  refine ⟨K,?_⟩
  intro S c d χ L hc hd hχ hn hl hw
  have h := hK hc ((Controlled.of_lipschitz hc hd).to_sqrt L) hχ hn hl
    (by simpa only [one_mul,add_zero] using hw)
  simpa only [P,smul_eq_mul,mul_pow,← mul_assoc] using h

end KAWA.WeightedComposeClient

assert_no_sorry KAWA.Cutoff.Controlled.of_lipschitz
#print axioms KAWA.Cutoff.Controlled.of_lipschitz
assert_no_sorry KAWA.Cutoff.prod_sup
#print axioms KAWA.Cutoff.prod_sup
assert_no_sorry KAWA.Cutoff.Controlled.prodMk
#print axioms KAWA.Cutoff.Controlled.prodMk
assert_no_sorry KAWA.Cutoff.Controlled.add
#print axioms KAWA.Cutoff.Controlled.add
assert_no_sorry KAWA.Cutoff.Controlled.sub
#print axioms KAWA.Cutoff.Controlled.sub
assert_no_sorry KAWA.Cutoff.Controlled.clm
#print axioms KAWA.Cutoff.Controlled.clm
assert_no_sorry KAWA.Cutoff.exists_smooth_control_with_sup
#print axioms KAWA.Cutoff.exists_smooth_control_with_sup
assert_no_sorry KAWA.Cutoff.exists_smooth_control
#print axioms KAWA.Cutoff.exists_smooth_control
assert_no_sorry KAWA.Cutoff.Controlled.to_sqrt
#print axioms KAWA.Cutoff.Controlled.to_sqrt
assert_no_sorry KAWA.Cutoff.Controlled.prodMk_sqrt
#print axioms KAWA.Cutoff.Controlled.prodMk_sqrt
assert_no_sorry KAWA.Cutoff.Controlled.add_sqrt
#print axioms KAWA.Cutoff.Controlled.add_sqrt
assert_no_sorry KAWA.Cutoff.Controlled.sub_sqrt
#print axioms KAWA.Cutoff.Controlled.sub_sqrt
assert_no_sorry KAWA.Cutoff.Controlled.clm_sqrt
#print axioms KAWA.Cutoff.Controlled.clm_sqrt
assert_no_sorry KAWA.Cutoff.exists_smooth_sqrt_control_with_sup
#print axioms KAWA.Cutoff.exists_smooth_sqrt_control_with_sup
assert_no_sorry KAWA.Cutoff.exists_smooth_sqrt_control
#print axioms KAWA.Cutoff.exists_smooth_sqrt_control
assert_no_sorry KAWA.Cutoff.sqrt_affine_bound
#print axioms KAWA.Cutoff.sqrt_affine_bound
assert_no_sorry KAWA.Cutoff.half_weight_sqrt_control_affine
#print axioms KAWA.Cutoff.half_weight_sqrt_control_affine
assert_no_sorry KAWA.Cutoff.half_weight_sqrt_control
#print axioms KAWA.Cutoff.half_weight_sqrt_control
assert_no_sorry KAWA.Cutoff.exists_weighted_smooth_control
#print axioms KAWA.Cutoff.exists_weighted_smooth_control
assert_no_sorry KAWA.Cutoff.exists_cutoff_gradient_source
#print axioms KAWA.Cutoff.exists_cutoff_gradient_source
