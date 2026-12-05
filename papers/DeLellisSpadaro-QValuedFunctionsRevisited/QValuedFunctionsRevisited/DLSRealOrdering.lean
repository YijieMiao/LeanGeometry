module

public import QValuedFunctionsRevisited.MatchingTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort

/-! # Sorting one-dimensional configurations

The squared-distance rearrangement inequality (Re) in the proof of DLS
Theorem 2.1 gives an isometry from Q real sheets to the closed chamber of
weakly increasing tuples. Sorting arbitrary tuples gives a nonexpansive
retraction, including along every coincidence face of the chamber.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set
variable {Q : ℕ}
attribute [local instance] matchingMetric

/-- The squared-distance rearrangement inequality (Re), DLS §2.1.2. -/
theorem sorted_sq_dist_sum_le {a b : Fin Q → ℝ} (ha : Monotone a) (hb : Monotone b)
    (p : Equiv.Perm (Fin Q)) :
    ∑ i, dist (a i) (b i)^2 ≤ ∑ i, dist (a i) (b (p i))^2 := by
  have hsum (u v : Fin Q → ℝ) :
      ∑ i, dist (u i) (v i)^2 = (∑ i, u i ^ 2) + (∑ i, v i ^ 2) - 2 * ∑ i, u i * v i := by
    simp only [Real.dist_eq, sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  rw [hsum, show (∑ i, dist (a i) (b (p i))^2) = _ from hsum a (b ∘ p)]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp p (fun i => b i ^ 2)]
  linarith [(ha.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := p)]

/-- Increasing enumeration of an unordered real configuration in the Euclidean norm. -/
def sortedReal (s : Sym ℝ Q) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 (sheets s ∘ Tuple.sort (sheets s))

theorem monotone_sortedReal (s : Sym ℝ Q) : Monotone (sortedReal s) :=
  Tuple.monotone_sort _

theorem ofFn_sortedReal (s : Sym ℝ Q) :
    (List.ofFn (sortedReal s) : Multiset ℝ) = s.val :=
  (Multiset.coe_eq_coe.mpr ((Tuple.sort (sheets s)).ofFn_comp_perm _)).trans (ofFn_sheets _)

/-- Simultaneously sorting the two Q-tuples realizes their matching distance. -/
theorem sortedReal_isometry : Isometry (sortedReal (Q := Q)) := by
  apply Isometry.of_dist_eq
  intro s t
  change pairingCost (sortedReal s) (sortedReal t) = matchingDist s t
  apply le_antisymm _ (matchingDist_le_pairingCost s t (ofFn_sortedReal s) (ofFn_sortedReal t))
  obtain ⟨p,hp⟩ := matchingDist_attained s t
  let σ := Tuple.sort (sheets s)
  let τ := Tuple.sort (sheets t)
  let q := σ.trans (p.trans τ.symm)
  calc
    _ ≤ pairingCost (sortedReal s) ((sortedReal t) ∘ q) := by
      rw [pairingCost_eq, pairingCost_eq]
      exact Real.sqrt_le_sqrt (sorted_sq_dist_sum_le (monotone_sortedReal s) (monotone_sortedReal t) q)
    _ = pairingCost (sheets s ∘ σ) ((sheets t ∘ p) ∘ σ) := by
      congr 1
      funext i
      change sheets t (τ (q i)) = sheets t (p (σ i))
      simp [q]
    _ = _ := (pairingCost_relabel _ _ σ).trans ((pairingCost_eq _ _).trans hp.symm)

/-- The range of the isometry is exactly the monotone chamber. -/
theorem range_sortedReal :
    Set.range (sortedReal (Q := Q)) = {x : EuclideanSpace ℝ (Fin Q) | Monotone x} := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact monotone_sortedReal a
  · intro hx
    let s : Sym ℝ Q := ⟨List.ofFn x.ofLp, by simp⟩
    have hp : (List.ofFn (sortedReal s)).Perm (List.ofFn x.ofLp) :=
      Multiset.coe_eq_coe.mp (ofFn_sortedReal s)
    have he := hp.eq_of_pairwise' (monotone_sortedReal s).sortedLE_ofFn.pairwise
      (show Monotone x.ofLp from hx).sortedLE_ofFn.pairwise
    refine ⟨s, ?_⟩
    exact WithLp.ofLp_injective _ (List.ofFn_inj.mp he)

/-- A 1-Lipschitz retraction of the whole Euclidean space onto the ordered chamber.
Together with the isometry this is the full real-target case of DLS Theorem 2.1. -/
theorem exists_sortedReal_retraction :
    ∃ ρ : EuclideanSpace ℝ (Fin Q) → Set.range (sortedReal (Q := Q)),
      LipschitzWith 1 ρ ∧ ∀ y : Set.range (sortedReal (Q := Q)), ρ y.val = y := by
  let F := forgetLabels (E := ℝ) (Q := Q)
  refine ⟨fun x => ⟨sortedReal (F x), mem_range_self _⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (sortedReal (F x)) (sortedReal (F y)) ≤ _
    rw [sortedReal_isometry.dist_eq]
    exact forgetLabels_lipschitz.dist_le_mul x y
  · rintro ⟨_, s, rfl⟩
    exact Subtype.ext (congrArg sortedReal (Subtype.ext (ofFn_sortedReal s) : F (sortedReal s) = s))

end BoundaryMinimizers
