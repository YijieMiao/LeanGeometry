module

public import QValuedFunctionsRevisited.Matching
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Topology of the matching metric

Forgetting labels on the ordered Euclidean product maps each closed ball
onto the matching-metric closed ball of the same radius. In particular the
space of unordered configurations in a finite-dimensional target is proper.
-/

public section
noncomputable section
namespace BoundaryMinimizers
open Set Metric
variable {E : Type*} {Q : ℕ} [NormedAddCommGroup E]

/-- Forget the ordering on the Q sheets of a point of the Euclidean product. -/
@[expose] def forgetLabels (a : PiLp 2 (fun _ : Fin Q => E)) : Sym E Q :=
  ⟨List.ofFn a.ofLp, by simp⟩

omit [NormedAddCommGroup E] in
/-- Two finite enumerations of the same multiset differ by a permutation. -/
theorem enumeration_perm {a b : Fin Q → E}
    (h : (List.ofFn a : Multiset E) = List.ofFn b) :
    ∃ p : Equiv.Perm (Fin Q), b ∘ p = a := by
  classical
  have hc (v : E) : Fintype.card {i // a i = v} = Fintype.card {i // b i = v} := by
    have he := congrArg (Multiset.count v) h
    rw [← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.count_map, Multiset.count_map] at he
    simp only [eq_comm (a := v), ← Finset.filter_val] at he
    simpa only [Fintype.card_subtype, Finset.card_def] using he
  let e (v : E) := Fintype.equivOfCardEq (hc v)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem matchingDist_le_pairingCost (s t : Sym E Q) {a b : Fin Q → E}
    (ha : (List.ofFn a : Multiset E) = s.val) (hb : (List.ofFn b : Multiset E) = t.val) :
    matchingDist s t ≤ pairingCost a b := by
  obtain ⟨p,rfl⟩ := enumeration_perm (ha.trans (ofFn_sheets s).symm)
  obtain ⟨q,rfl⟩ := enumeration_perm (hb.trans (ofFn_sheets t).symm)
  calc
    _ ≤ _ := matchingDist_le s t (p.symm.trans q)
    _ = pairingCost (sheets s ∘ p) ((sheets t ∘ (p.symm.trans q)) ∘ p) :=
      (pairingCost_relabel _ _ p).symm
    _ = _ := by simp [Function.comp_assoc]

attribute [local instance] matchingMetric

theorem forgetLabels_lipschitz :
    LipschitzWith 1 (forgetLabels (E := E) (Q := Q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one, one_mul]
  change matchingDist (forgetLabels a) (forgetLabels b) ≤ pairingCost a.ofLp b.ofLp
  exact (matchingDist_le_pairingCost (forgetLabels a) (forgetLabels b) (a := a.ofLp) (b := b.ofLp) rfl rfl)

theorem forgetLabels_image_closedBall (s : Sym E Q) (r : ℝ) :
    forgetLabels '' closedBall (WithLp.toLp 2 (sheets s)) r = closedBall s r := by
  have hs : forgetLabels (WithLp.toLp 2 (sheets s)) = s := Subtype.ext (ofFn_sheets _)
  ext t
  constructor
  · rintro ⟨b,hb,rfl⟩
    rw [← hs]
    exact (forgetLabels_lipschitz.dist_le_mul _ _).trans (by simpa using hb)
  · intro ht
    obtain ⟨p,hp⟩ := matchingDist_attained s t
    let b := WithLp.toLp 2 (sheets t ∘ p)
    refine ⟨b, ?_, Subtype.ext ((Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets _))⟩
    change dist b (WithLp.toLp 2 (sheets s)) ≤ r
    rw [dist_comm]
    change pairingCost (sheets s) (sheets t ∘ p) ≤ r
    rw [pairingCost_eq]
    change matchingDist t s ≤ r at ht
    rw [matchingDist_comm, hp] at ht
    exact ht

/-- Properness, and hence completeness and separability, for the Euclidean target of DLS. -/
theorem matching_properSpace [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ProperSpace (Sym E Q) := by
  constructor
  intro s r
  rw [← forgetLabels_image_closedBall]
  exact (isCompact_closedBall _ _).image forgetLabels_lipschitz.continuous

end BoundaryMinimizers
