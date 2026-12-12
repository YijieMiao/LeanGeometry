module

public import LeanWorkspace.KAWA.GHConverges
public import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Tactic.Linarith

/-!
# Equivalence with the Mathlib Gromov–Hausdorff topology

The notes define the tolerance using two maps. Mathlib instead uses the
infimum over common ambient spaces. The constants need not be identified.
-/

public section

namespace KAWA

open scoped NNReal
open Set Metric GromovHausdorff Filter Topology

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {ε : Set.Ioi (0 : ℝ)}

/-- The metric step from a surjective projection to (2.5)–(2.8), used at (5.63)–(5.68). -/
theorem ghClose_of_surjective (F : X → Y) (hs : Function.Surjective F)
    (h : ∀ a b, |dist a b - dist (F a) (F b)| ≤ ε.val) : GHClose X Y ε := by
  obtain ⟨G, hG⟩ := hs.hasRightInverse
  refine ⟨F, G, h, ?_, ?_, ?_⟩
  · intro a b
    rw [abs_sub_comm]
    simpa only [hG a, hG b] using h (G a) (G b)
  · intro a
    simpa only [hG (F a), dist_self, sub_zero, abs_dist] using h a (G (F a))
  · intro b
    rw [hG b, dist_self]
    exact ε.property.le

/-- A two-point obstruction to collapsing onto a space of fixed positive diameter. -/
theorem not_ghClose_of_small_dist (a b : Y) (h : ∀ x x' : X, dist x x' + ε.val < dist a b) :
    ¬ GHClose X Y ε := by
  rintro ⟨_, G, _, hG, _, _⟩
  linarith only [(abs_le.mp (hG a b)).2, h (G a) (G b)]

variable [Nonempty X] [Nonempty Y]

theorem GHClose.ghDist_le (h : GHClose X Y ε) : ghDist X Y ≤ ε.val / 2 + ε.val := by
  obtain ⟨F, G, hF, _, _, hY⟩ := h
  simpa only [zero_add] using ghDist_le_of_approx_subsets (s := univ)
    (fun x : (univ : Set X) => F x.val) (ε₁ := 0) (ε₂ := ε.val) (ε₃ := ε.val)
    (fun x => ⟨x, mem_univ _, le_of_eq (dist_self _)⟩)
    (fun y => ⟨⟨G y, mem_univ _⟩, hY y⟩)
    (fun x x' => hF x.val x'.val)

theorem ghClose_of_ghDist_lt (h : ghDist X Y < ε.val / 2) : GHClose X Y ε := by
  obtain ⟨i, j, hi, hj, e⟩ := ghDist_eq_hausdorffDist X Y
  rw [e] at h
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty i) (range_nonempty j)
    (isCompact_range hi.continuous).isBounded (isCompact_range hj.continuous).isBounded
  have hf (x : X) : ∃ y, dist (i x) (j y) < ε.val / 2 := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) h hfin
    exact ⟨y, hy⟩
  have hg (y : Y) : ∃ x, dist (j y) (i x) < ε.val / 2 := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) h hfin
    exact ⟨x, (dist_comm _ _).trans_lt hx⟩
  choose F hF using hf
  choose G hG using hg
  refine ⟨F, G, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [← hi.dist_eq, ← hj.dist_eq, ← Real.dist_eq]
    exact (dist_dist_dist_le _ _ _ _).trans (by linarith only [hF a, hF b])
  · intro a b
    rw [← hj.dist_eq, ← hi.dist_eq, ← Real.dist_eq]
    exact (dist_dist_dist_le _ _ _ _).trans (by linarith only [hG a, hG b])
  · intro a
    rw [← hi.dist_eq]
    exact (dist_triangle _ (j (F a)) _).trans (by linarith only [hF a, hG (F a)])
  · intro b
    rw [← hj.dist_eq]
    exact (dist_triangle _ (i (G b)) _).trans (by linarith only [hG b, hF (G b)])

end

/-- On Mathlib's domain of nonempty compact spaces, the two convergence notions agree. -/
theorem ghConverges_iff_tendsto (X : ℝ≥0 → Type*) (Y : Type*) [∀ t, MetricSpace (X t)]
    [MetricSpace Y] [∀ t, CompactSpace (X t)] [CompactSpace Y]
    [∀ t, Nonempty (X t)] [Nonempty Y] :
    GHConverges X Y ↔ Tendsto (fun t => ghDist (X t) Y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨T, hT⟩ := h ⟨ε / 2, half_pos hε⟩
    refine ⟨T, fun t ht => ?_⟩
    have h₀ : 0 ≤ ghDist (X t) Y := dist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
    have h₁ : ghDist (X t) Y ≤ ε / 2 / 2 + ε / 2 := (hT t ht).ghDist_le
    linarith
  · intro h ε
    obtain ⟨T, hT⟩ := h _ (half_pos ε.property)
    refine ⟨T, fun t ht => ghClose_of_ghDist_lt ?_⟩
    have h' := hT t ht
    rw [Real.dist_eq, sub_zero] at h'
    exact (le_abs_self _).trans_lt h'

end KAWA
