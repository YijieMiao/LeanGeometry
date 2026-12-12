module

public import LeanWorkspace.KAWA.FlatGeometry
import Mathlib.Tactic.Linarith

/-!
# The distance comparison required in §5.13

An independent sufficient criterion in terms of lengths of admissible paths.
The lower bound has to be uniform in the path, including paths whose length
in the background geometry is unbounded. This is not inferred from uniform
convergence of quadratic forms.
-/

public section

namespace KAWA
open Set Metric Filter Topology
open scoped NNReal

/-- A sufficient metric criterion for a family of surjective maps to give
Gromov–Hausdorff convergence. The lifted curves in the upper bound may be
chosen after fixing a tolerance. Their background lengths must then have a
uniform bound. No bound on the background lengths of minimizing curves for
the evolving metric is assumed. -/
theorem ghConverges_of_path_comparison
    (X : ℝ≥0 → Type*) (Y : Type*) [∀ t, MetricSpace (X t)] [MetricSpace Y]
    [∀ t, CompactSpace (X t)] [CompactSpace Y]
    (π : ∀ t, X t → Y) (surj : ∀ t, Function.Surjective (π t))
    (P : ∀ t, X t → X t → Type*)
    (L B R : ∀ t, ∀ x y : X t, P t x y → ℝ)
    (hd : ∀ t x y, dist x y = sInf (range (L t x y)))
    (hb : ∀ t x y c, dist (π t x) (π t y) ≤ B t x y c)
    (hlift : ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ t x y, ∃ c,
      B t x y c ≤ dist (π t x) (π t y) + α ∧ R t x y c ≤ C)
    (hcomp : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ≥0, ∀ t ≥ T, ∀ x y c,
      (1 - δ) * B t x y c ≤ L t x y c ∧ L t x y c ≤ B t x y c + δ * R t x y c) :
    GHConverges X Y := by
  intro ε
  have he : 0 < ε.val := ε.property
  obtain ⟨C, hc, lift⟩ := hlift _ (half_pos he)
  let D := diam (univ : Set Y)
  have hD : 0 ≤ D := diam_nonneg
  let δ := min (1 : ℝ) (ε.val / 2 / (D + C))
  have hp : 0 < D + C := add_pos_of_nonneg_of_pos hD hc
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (half_pos he) hp)
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr (min_le_left _ _)
  have hδC : δ * (D + C) ≤ ε.val / 2 := (le_div_iff₀ hp).mp (min_le_right _ _)
  obtain ⟨T, ht⟩ := hcomp δ hδ
  refine ⟨T, fun t h => ghClose_of_surjective (π t) (surj t) ?_⟩
  intro x y
  obtain ⟨c, hc₁, hc₂⟩ := lift t x y
  have hbd : dist (π t x) (π t y) ≤ D :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have low (b) (hmem : b ∈ range (L t x y)) :
      (1 - δ) * dist (π t x) (π t y) ≤ b := by
    obtain ⟨p, rfl⟩ := hmem
    exact (mul_le_mul_of_nonneg_left (hb t x y p) hδ').trans (ht t h x y p).1
  have hl := le_csInf (range_nonempty_iff_nonempty.mpr ⟨c⟩) low
  have hu := (csInf_le (show BddBelow (range (L t x y)) from ⟨_, fun _ => low _⟩)
    (mem_range_self c)).trans (ht t h x y c).2
  rw [hd]
  apply abs_le.mpr
  constructor
  · linarith only [hl, hδC, he, mul_le_mul_of_nonneg_left hbd hδ.le, mul_pos hδ hc]
  · linarith only [hu, hδC, hc₁, mul_le_mul_of_nonneg_left hc₂ hδ.le, mul_nonneg hδ.le hD]

namespace Flat

/-- The projection is a product projection in the marking. For every large
time a minimizing segment has endpoints separated by half a period downstairs
while its length upstairs is less than a quarter period. Compare (5.67). -/
theorem projected_distance_failure :
    ∃ T : ℝ≥0, ∀ t ≥ T,
      ∃ p q : Torus (parameter t),
        dist (marking (parameter t) p).1 (marking (parameter t) q).1 = 1/2 ∧
        dist p q < 1/4 := by
  obtain ⟨T, hT⟩ := eventually_small_dist ⟨1/4, by norm_num⟩
  refine ⟨T, ?_⟩
  intro t ht
  let m := marking (parameter t)
  refine ⟨m.symm (↑((1:ℝ)/2),0), m.symm (0,0), ?_, hT t ht _ _⟩
  simp only [m, AddEquiv.apply_symm_apply, dist_zero_right, AddCircle.norm_half_period_eq, abs_one]

/-- Pointwise positive forms converge uniformly on the Euclidean unit ball,
yet their compact marked flat quotients collapse to a point and not the base.
The local formula and minimizing segments are proved independently. -/
theorem flat_quotient_counterexample :
    (∀ t : ℝ≥0, ∀ v : ℝ × ℝ, v ≠ 0 → 0 < torusForm (parameter t).val v) ∧
    (∀ ε > (0:ℝ), ∃ T : ℝ≥0, ∀ t ≥ T, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 →
      |torusForm (parameter t).val v - v.1 ^ 2| < ε) ∧
    GHConverges (fun t => Torus (parameter t)) Unit ∧
    ¬ GHConverges (fun t => Torus (parameter t)) Circle := by
  refine ⟨fun t _ hv => torusForm_pos (parameter t).property hv, ?_,
    collapses_to_point, not_converges_to_circle⟩
  intro ε hε
  obtain ⟨T,ht⟩ := eventually_atTop.mp (eventually_torusForm_estimates hε)
  refine ⟨⟨max T 0, le_max_right _ _⟩, ?_⟩
  intro t h
  exact (ht t.val ((le_max_left T 0).trans h)).1

end Flat
end KAWA
