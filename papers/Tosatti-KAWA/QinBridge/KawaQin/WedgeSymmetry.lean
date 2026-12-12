module

public import LeanWorkspace.KAWA.VolumeWedge
public import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype

/-!
# Symmetry of mixed top powers

Both the row and column permutations change under a relabeling of the
factors. Their signs cancel. In particular, all choices of the positions of
the same number of factors of a fixed form give identical coefficients.
-/

public section
namespace KAWA
open Equiv
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Permuting the even-degree factors leaves the top coefficient unchanged. -/
theorem topWedgeCoeff_comp_perm (B : Fin n → Mat) (π : Perm (Fin n)) :
    topWedgeCoeff (B ∘ π) = topWedgeCoeff B := by
  unfold topWedgeCoeff
  symm
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun τ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ ?_
  have hs : ((Perm.sign π : ℤ) : ℂ) * ((Perm.sign π : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hp := Equiv.prod_comp π (fun i ↦ B i (σ i) (τ i))
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul,
    Function.comp_apply, Perm.mul_apply, hp]
  rw [← one_mul (((Perm.sign τ : ℤ) : ℂ) * _), ← hs]
  ac_rfl

/-- Mixed coefficients depend only on the number of slots occupied by A. -/
theorem topWedgeCoeff_eq_of_card_eq (A G : Mat) (S T : Finset (Fin n))
    (h : S.card = T.card) :
    topWedgeCoeff (fun i ↦ if i ∈ S then A else G) =
      topWedgeCoeff (fun i ↦ if i ∈ T then A else G) := by
  let e : {i // i ∈ S} ≃ {i // i ∈ T} := Finset.equivOfCardEq h
  rw [← topWedgeCoeff_comp_perm (fun i ↦ if i ∈ T then A else G) e.extendSubtype]
  apply congrArg topWedgeCoeff
  funext i
  by_cases hi : i ∈ S
  · simp only [Function.comp_apply, ite_eq_left hi, ite_eq_left (e.extendSubtype_mem i hi)]
  · simp only [Function.comp_apply, ite_eq_right hi, ite_eq_right (e.extendSubtype_not_mem i hi)]

/-- The sum over all placements equals the binomial coefficient times
one chosen mixed coefficient. This includes k = 0 and k = n. -/
theorem sum_powersetCard_topWedgeCoeff (A G : Mat) (k : ℕ) (S : Finset (Fin n))
    (h : S.card = k) :
    (∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      topWedgeCoeff (fun i ↦ if i ∈ T then A else G)) =
        (n.choose k : ℂ) * topWedgeCoeff (fun i ↦ if i ∈ S then A else G) := by
  calc
    _ = ∑ _T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        topWedgeCoeff (fun i ↦ if i ∈ S then A else G) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      exact topWedgeCoeff_eq_of_card_eq A G T S ((Finset.mem_powersetCard.mp hT).2.trans h.symm)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

end KAWA
