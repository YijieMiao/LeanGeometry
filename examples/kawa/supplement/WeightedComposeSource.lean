module

public import WeightedComposeGrowth
public import WeightedLowerProduct

/-!
# Smooth sources involving a weighted gradient

The first argument can collect any number of lower-order terms or
coefficients. Its range is independent of the full Hölder bound. The
second argument is the gradient multiplied by a single cutoff.
-/

public section
namespace KAWA.Cutoff
open Set
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Fixed constants for a smooth source on a pair of fields, one with
a square-root bound and one controlled only after squaring its cutoff. -/
theorem exists_weighted_smooth_control [FiniteDimensional ℝ G]
    (M N D B a b : ℝ≥0) (P : F × G → H)
    (hP : ContDiffOn ℝ 1 P (Metric.closedBall 0 (max M N : ℝ≥0))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F}
      {g : ParabolicPoint E → G} {χ : ParabolicPoint E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, ‖f p‖ ≤ M) → Controlled (1/2) (D*(1+NNReal.sqrt L)) S f →
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖g p‖ ≤ N) → LipschitzOnWith B χ S →
      LipschitzOnWith (a*L+b) (fun p ↦ χ p ^ 2 • g p) S →
      Controlled (1/2) (K*(1+NNReal.sqrt L)) S (fun p ↦ P (f p,χ p • g p)) := by
  obtain ⟨A,hA⟩ := half_weight_sqrt_control_affine (E := E) (F := G) N B a b
  obtain ⟨C,hC⟩ := exists_smooth_sqrt_control (E := E) (max M N) P hP
  refine ⟨C*(1+max D A),?_⟩
  intro S f g χ L hf hF hc hg hl hw
  obtain ⟨hN,hG⟩ := hA hc hg hl hw
  exact hC (prod_sup hf hN) (hF.prodMk_sqrt hG)

/-- Direct use in a local equation. The input budget L bounds the
gradient of the localized field χ² u. A uniform prefactor is chosen
before the cylinder, the unknown and L. -/
theorem exists_cutoff_gradient_source [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ G]
    (M N D B : ℝ≥0) (P : F × (E →L[ℝ] G) → H)
    (hP : ContDiffOn ℝ 1 P (Metric.closedBall 0 (max M N : ℝ≥0))) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {f : ParabolicPoint E → F}
      {u : ℝ → E → G} {χ : ℝ → E → ℝ} {L : ℝ≥0},
      (∀ p ∈ S, ‖f p‖ ≤ M) → Controlled (1/2) (D*(1+NNReal.sqrt L)) S f →
      (∀ p ∈ S, DifferentiableAt ℝ (χ p.time) p.space ∧
        DifferentiableAt ℝ (u p.time) p.space) →
      (∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B) →
      (∀ p ∈ S, ‖u p.time p.space‖ ≤ N) →
      (∀ p ∈ S, ‖fderiv ℝ (u p.time) p.space‖ ≤ N) →
      LipschitzOnWith B (fun p ↦ χ p.time p.space) S →
      LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S →
      LipschitzOnWith N (fun p ↦ u p.time p.space) S →
      LipschitzOnWith L (fun p ↦ fderiv ℝ (fun y ↦ χ p.time y ^ 2 • u p.time y) p.space) S →
      Controlled (1/2) (K*(1+NNReal.sqrt L)) S
        (fun p ↦ P (f p, χ p.time p.space • fderiv ℝ (u p.time) p.space)) := by
  obtain ⟨K,hK⟩ := exists_weighted_smooth_control (E := E) M N D B 1 (2*(B*B+2*B)*N) P hP
  refine ⟨K,?_⟩
  intro S f u χ L hf hF hd hc hD hu hDu hχ hχ' hU hV
  have hw := weighted_gradient_lipschitz hd hc hD hu hχ hχ' hU hV
  rw [← one_mul L] at hw
  exact hK hf hF hc hDu hχ hw

end KAWA.Cutoff
