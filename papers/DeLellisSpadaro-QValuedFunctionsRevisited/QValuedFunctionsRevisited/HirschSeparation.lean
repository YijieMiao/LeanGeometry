module

public import QValuedFunctionsRevisited.Matching
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Separation and strict distance inequalities in Hirsch's Appendix B

Hirsch, arXiv:1402.2559v1, p. 46, sets sep(T) to zero on collapsed tuples.
Lemma B.4 quantifies over all tuples, including collapsed ones. Lemma B.5(ii)
quantifies over all pairs, including equal inputs outside the ball.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set

private def pairDistances {E : Type*} [MetricSpace E] {Q : ℕ} (T : Sym E Q) :
    Finset ℝ := by
  classical
  let s := T.val.toFinset
  exact ((s ×ˢ s).filter (fun ab => ab.1 ≠ ab.2)).image fun ab => dist ab.1 ab.2

/-- Hirsch's separation of a multiset, with the value 0 for a single support point. -/
def hirschSeparation {E : Type*} [MetricSpace E] {Q : ℕ} (T : Sym E Q) : ℝ := by
  classical
  exact if h : (pairDistances T).Nonempty then (pairDistances T).min' h else 0

private theorem mem_pairDistances {E : Type*} [MetricSpace E] {Q : ℕ} (T : Sym E Q) (r : ℝ) :
    r ∈ pairDistances T ↔ ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ dist a b = r := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hs
    exact ⟨a, Multiset.mem_toFinset.mp ha, b, Multiset.mem_toFinset.mp hb, hne, rfl⟩
  · rintro ⟨a,ha,b,hb,hne,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ha,Multiset.mem_toFinset.mpr hb⟩,hne⟩,rfl⟩

theorem hirschSeparation_replicate {E : Type*} [MetricSpace E] (Q : ℕ) (a : E) :
    hirschSeparation (Sym.replicate Q a) = 0 := by
  have he : pairDistances (Sym.replicate Q a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨x,hx,y,hy,h, _⟩ := (mem_pairDistances _ _).mp hr
    exact h ((Sym.mem_replicate.mp hx).2.trans (Sym.mem_replicate.mp hy).2.symm)
  simp [hirschSeparation, he]

theorem hirschSeparation_nonneg {E : Type*} [MetricSpace E] {Q : ℕ} (T : Sym E Q) :
    0 ≤ hirschSeparation T := by
  unfold hirschSeparation
  split_ifs with h
  · obtain ⟨a,_,b,_,_,he⟩ := (mem_pairDistances T _).mp (Finset.min'_mem _ h)
    exact he ▸ dist_nonneg
  · exact le_rfl

theorem hirschSeparation_pos_iff {E : Type*} [MetricSpace E] {Q : ℕ} (T : Sym E Q) :
    0 < hirschSeparation T ↔ ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
  unfold hirschSeparation
  split_ifs with h
  · obtain ⟨a,ha,b,hb,hn,he⟩ := (mem_pairDistances T _).mp (Finset.min'_mem _ h)
    exact ⟨fun _ => ⟨a,ha,b,hb,hn⟩, fun _ => he ▸ dist_pos.mpr hn⟩
  · refine ⟨False.elim ∘ lt_irrefl _, ?_⟩
    rintro ⟨a,ha,b,hb,hn⟩
    exact (h ⟨_,(mem_pairDistances T _).mpr ⟨a,ha,b,hb,hn,rfl⟩⟩).elim

theorem hirschSeparation_le_dist {E : Type*} [MetricSpace E] {Q : ℕ} {T : Sym E Q}
    {a b : E} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
    hirschSeparation T ≤ dist a b := by
  have h := (mem_pairDistances T _).mpr ⟨a,ha,b,hb,hne,rfl⟩
  have hh : (pairDistances T).Nonempty := ⟨_,h⟩
  rw [hirschSeparation, dite_eq_left hh]
  exact Finset.min'_le _ _ h

theorem lt_hirschSeparation_of_pairwise {E : Type*} [MetricSpace E] {Q : ℕ}
    {T : Sym E Q} {r : ℝ} (hp : ∃ a ∈ T, ∃ b ∈ T, a ≠ b)
    (hgap : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → r < dist a b) : r < hirschSeparation T := by
  obtain ⟨a,ha,b,hb,hne⟩ := hp
  have hh : (pairDistances T).Nonempty := ⟨_, (mem_pairDistances T _).mpr ⟨a,ha,b,hb,hne,rfl⟩⟩
  rw [hirschSeparation, dite_eq_left hh, Finset.lt_min'_iff]
  intro s hs
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (mem_pairDistances T s).mp hs
  exact hgap x hx y hy hxy

theorem le_hirschSeparation {E : Type*} [MetricSpace E] {Q : ℕ} {T : Sym E Q} {r : ℝ}
    (hne : ∃ a ∈ T, ∃ b ∈ T, a ≠ b)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → r ≤ dist a b) : r ≤ hirschSeparation T := by
  obtain ⟨a,ha,b,hb,hab⟩ := hne
  have hp : (pairDistances T).Nonempty :=
    ⟨_, (mem_pairDistances _ _).mpr ⟨a,ha,b,hb,hab,rfl⟩⟩
  rw [hirschSeparation, dite_eq_left hp, Finset.le_min'_iff]
  intro x hx
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := (mem_pairDistances _ _).mp hx
  exact hsep _ ha _ hb hab

/-- For the explicit input Q⟦0⟧ to B.4, the first strict inequality already fails,
independently of ε and of the diameter constant. This applies at every positive Q. -/
theorem hirsch_lemma_b4_collapsed_counterexample (Q : ℕ) (ε : ℝ) :
    ¬ ∃ S : Sym ℝ Q, (∀ x ∈ S, x ∈ Sym.replicate Q (0:ℝ)) ∧
      matchingDist (Sym.replicate Q 0) S < ε * hirschSeparation S := by
  rintro ⟨S,hS,hd⟩
  have he : S = Sym.replicate Q 0 :=
    Sym.eq_replicate_iff.mpr fun x hx => (Sym.mem_replicate.mp (hS x hx)).2
  rw [he, matchingDist_self, hirschSeparation_replicate, mul_zero] at hd
  exact lt_irrefl _ hd

/-- Concrete noncollapsed center and positive radius satisfying the numerical premise
of B.5 for which no map can satisfy its strict inequality on all the claimed pairs. -/
theorem hirsch_lemma_b5_diagonal_counterexample :
    ∃ (T : Sym ℝ 2) (s : ℝ), 0 < 4*s ∧ 4*s < hirschSeparation T ∧
      ¬ ∃ θ : Sym ℝ 2 → Sym ℝ 2, ∀ S₁ S₂, s < matchingDist S₁ T →
        matchingDist (θ S₁) (θ S₂) < matchingDist S₁ S₂ := by
  classical
  let T : Sym ℝ 2 := ⟨{0,1}, by simp⟩
  let U := Sym.replicate 2 (0:ℝ)
  have hzero : (0:ℝ) ∈ T := by change (0:ℝ) ∈ ({0,1} : Multiset ℝ); simp
  have hone : (1:ℝ) ∈ T := by change (1:ℝ) ∈ ({0,1} : Multiset ℝ); simp
  have hpair : (pairDistances T).Nonempty :=
    ⟨_, (mem_pairDistances T _).mpr ⟨0,hzero,1,hone,zero_ne_one,rfl⟩⟩
  have hsep : 0 < hirschSeparation T := by
    rw [hirschSeparation, dite_eq_left hpair, Finset.lt_min'_iff]
    intro r hr
    obtain ⟨a,_,b,_,hn,rfl⟩ := (mem_pairDistances T r).mp hr
    exact dist_pos.mpr hn
  have hne : U ≠ T := by
    intro h
    rw [← h] at hone
    exact one_ne_zero (Sym.mem_replicate.mp hone).2
  let _ := matchingMetric 2 ℝ
  have hd : 0 < matchingDist U T := dist_pos.mpr hne
  let s := min (hirschSeparation T / 8) (matchingDist U T / 2)
  have hs₀ : 0 < s := lt_min (by linarith) (by linarith)
  have hs₁ : s ≤ hirschSeparation T / 8 := min_le_left _ _
  have hs₂ : s ≤ matchingDist U T / 2 := min_le_right _ _
  refine ⟨T, s, by linarith, by linarith, ?_⟩
  rintro ⟨θ,hθ⟩
  have h := hθ U U (by linarith)
  simp only [matchingDist_self, lt_self_iff_false] at h

/-- The proposed example β = ε^Q 3^(4−Q²) also fails for a noncollapsed tuple
when ε = Q = 2. Every possible output still supported on {0,1} has separation at most one. -/
theorem hirsch_b4_suggested_constant_counterexample :
    let T : Sym ℝ 2 := ⟨{0,1}, by simp⟩
    let β := (2:ℝ)^2 * 3^((4:ℤ)-2^2)
    ¬ ∃ S : Sym ℝ 2, (∀ x ∈ S, x ∈ T) ∧
      β * Metric.diam {x | x ∈ T} < hirschSeparation S := by
  classical
  dsimp only
  rintro ⟨S,hs,hgap⟩
  have hd : Metric.diam {x : ℝ | x ∈ (⟨{0,1}, by simp⟩ : Sym ℝ 2).val} = 1 := by
    have he : {x : ℝ | x ∈ (⟨{0,1}, by simp⟩ : Sym ℝ 2).val} = ({0,1} : Set ℝ) := by
      ext x
      change x ∈ ({0,1} : Multiset ℝ) ↔ x ∈ ({0,1} : Set ℝ)
      simp
    rw [he, Metric.diam_pair]
    norm_num [Real.dist_eq]
  change (2:ℝ)^2 * 3^((4:ℤ)-2^2) * Metric.diam {x : ℝ | x ∈ ({0,1} : Multiset ℝ)} < hirschSeparation S at hgap
  change Metric.diam {x : ℝ | x ∈ ({0,1} : Multiset ℝ)} = 1 at hd
  rw [hd] at hgap
  norm_num at hgap
  have hle : hirschSeparation S ≤ 1 := by
    unfold hirschSeparation
    split_ifs with h
    · have hmin := (mem_pairDistances S _).mp (Finset.min'_mem _ h)
      obtain ⟨a,ha,b,hb,_,he⟩ := hmin
      rw [← he]
      have hchoices (x : ℝ) (hx : x ∈ S) : x=0 ∨ x=1 := by
        have H := hs x hx
        change x ∈ ({0,1} : Multiset ℝ) at H
        simpa using H
      rcases hchoices a ha with rfl | rfl <;> rcases hchoices b hb with rfl | rfl <;>
        norm_num [Real.dist_eq]
    · norm_num
  linarith

end BoundaryMinimizers
