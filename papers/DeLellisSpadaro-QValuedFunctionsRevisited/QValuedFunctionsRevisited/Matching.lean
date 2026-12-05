module

public import Mathlib.Data.Sym.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.List.FinRange

/-! # Almgren's matching metric

Definition 0.2 of De Lellis–Spadaro (and Section 2 of the boundary manuscript).
The carrier is a multiset of fixed cardinality. A chosen enumeration lets us
minimize over a finite permutation group. All simultaneous relabelings are
isometries for the underlying product distance.
-/

public section
noncomputable section
namespace BoundaryMinimizers

variable {Q : ℕ} {E : Type*}

private def asVector (s : Sym E Q) : List.Vector E Q :=
  ⟨s.val.toList, s.val.length_toList.trans s.property⟩

/-- A labeling for evaluating finite sums over the sheets. -/
def sheets (s : Sym E Q) : Fin Q → E := (asVector s).get

theorem ofFn_sheets (s : Sym E Q) : (List.ofFn (sheets s) : Multiset E) = s.val := by
  have h := congrArg Subtype.val (List.Vector.ofFn_get (asVector s))
  rw [sheets, ← List.Vector.toList_ofFn]
  exact (congrArg (fun l : List E => (l : Multiset E)) h).trans s.val.coe_toList

variable [NormedAddCommGroup E]

/-- Cost of pairing sheets with equal indices in two ordered presentations. -/
@[expose] def pairingCost (a b : Fin Q → E) : ℝ :=
  dist (WithLp.toLp 2 a : PiLp 2 (fun _ : Fin Q => E)) (WithLp.toLp 2 b)

theorem pairingCost_eq (a b : Fin Q → E) :
    pairingCost a b = Real.sqrt (∑ i, dist (a i) (b i) ^ 2) :=
  PiLp.dist_eq_of_L2 _ _

theorem pairingCost_relabel (a b : Fin Q → E) (p : Equiv.Perm (Fin Q)) :
    pairingCost (a ∘ p) (b ∘ p) = pairingCost a b := by
  rw [pairingCost_eq, pairingCost_eq]
  exact congrArg Real.sqrt (Equiv.sum_comp p (fun i => dist (a i) (b i) ^ 2))

private def optimal (s t : Sym E Q) : Equiv.Perm (Fin Q) :=
  (Finite.exists_min (fun p : Equiv.Perm (Fin Q) => pairingCost (sheets s) (sheets t ∘ p))).choose

/-- De Lellis–Spadaro's distance G. -/
def matchingDist (s t : Sym E Q) : ℝ := pairingCost (sheets s) (sheets t ∘ optimal s t)

theorem matchingDist_le (s t : Sym E Q) (p : Equiv.Perm (Fin Q)) :
    matchingDist s t ≤ pairingCost (sheets s) (sheets t ∘ p) :=
  (Finite.exists_min (fun p : Equiv.Perm (Fin Q) => pairingCost (sheets s) (sheets t ∘ p))).choose_spec p

theorem matchingDist_attained (s t : Sym E Q) :
    ∃ p : Equiv.Perm (Fin Q), matchingDist s t =
      Real.sqrt (∑ i, dist (sheets s i) (sheets t (p i)) ^ 2) :=
  ⟨optimal s t, pairingCost_eq _ _⟩

theorem matchingDist_self (s : Sym E Q) : matchingDist s s = 0 := by
  apply le_antisymm _ dist_nonneg
  exact (matchingDist_le s s (Equiv.refl _)).trans_eq (dist_self _)

private theorem matchingDist_swap_le (s t : Sym E Q) : matchingDist t s ≤ matchingDist s t := by
  let p := optimal s t
  calc
    matchingDist t s ≤ pairingCost (sheets t) (sheets s ∘ p.symm) := matchingDist_le _ _ _
    _ = pairingCost (sheets t ∘ p) ((sheets s ∘ p.symm) ∘ p) := (pairingCost_relabel _ _ p).symm
    _ = pairingCost (sheets t ∘ p) (sheets s) := by simp [Function.comp_assoc]
    _ = matchingDist s t := dist_comm _ _

theorem matchingDist_comm (s t : Sym E Q) : matchingDist s t = matchingDist t s :=
  le_antisymm (matchingDist_swap_le t s) (matchingDist_swap_le s t)

theorem matchingDist_triangle (s t u : Sym E Q) :
    matchingDist s u ≤ matchingDist s t + matchingDist t u := by
  let p := optimal s t
  let q := optimal t u
  calc
    matchingDist s u ≤ pairingCost (sheets s) (sheets u ∘ p.trans q) := matchingDist_le _ _ _
    _ ≤ pairingCost (sheets s) (sheets t ∘ p) +
        pairingCost (sheets t ∘ p) ((sheets u ∘ q) ∘ p) := dist_triangle _ _ _
    _ = matchingDist s t + matchingDist t u := by rw [pairingCost_relabel]; rfl

theorem eq_of_matchingDist_zero {s t : Sym E Q} (h : matchingDist s t = 0) : s = t := by
  let p := optimal s t
  have heq : (WithLp.toLp 2 (sheets s) : PiLp 2 (fun _ : Fin Q => E)) =
      WithLp.toLp 2 (sheets t ∘ p) := dist_eq_zero.mp h
  have heq' := congrArg WithLp.ofLp heq
  apply Subtype.ext
  rw [← ofFn_sheets s, ← ofFn_sheets t]
  change sheets s = sheets t ∘ p at heq'
  rw [heq']
  exact Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm (sheets t))

/-- The metric on the symmetric power used for Q-valued Dirichlet problems. -/
@[expose, implicit_reducible] def matchingMetric (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MetricSpace (Sym E Q) where
  dist := matchingDist
  dist_self := matchingDist_self
  dist_comm := matchingDist_comm
  dist_triangle := matchingDist_triangle
  eq_of_dist_eq_zero := eq_of_matchingDist_zero

end BoundaryMinimizers
