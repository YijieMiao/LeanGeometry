module

public import MixedFrame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Type and reconstruction of the mixed tensor components

Multiplication by the complex structure in one real input acts by
the chosen eigenvalue in that slot. Summing the components over all
type sequences reconstructs the complexification on all real inputs.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
local notation "Ten(" n ")" => (E [×n]→L[ℝ] ℝ)

private theorem rotated_weight (s r : Bool) :
    mixedWeight s r * ((if r then -1 else 1 : ℝ) : ℂ) =
      (if s then Complex.I else -Complex.I) * mixedWeight s (!r) := by
  cases s <;> cases r <;> simp [mixedWeight,← mul_div_assoc,Complex.I_mul_I] <;>
    simp [div_eq_mul_inv]

/-- The two types have the required complex-linear and conjugate-linear
action on the indicated slot. This also fixes the sign convention. -/
theorem mixedComponent_update_J {J : E →L[ℝ] E} (hJJ : ∀ v, J (J v) = -v)
    (σ : Fin m → Bool) (T : Ten(m)) (v : Fin m → E) (k : Fin m) :
    mixedComponent J σ T (update v k (J (v k))) =
      (if σ k then Complex.I else -Complex.I) * mixedComponent J σ T v := by
  let τ : (Fin m → Bool) → Fin m → Bool := fun η ↦ update η k (!η k)
  have hτ : Involutive τ := by
    intro η
    simp [τ,update_idem]
  let c := fun η : Fin m → Bool ↦ ∏ i, mixedWeight (σ i) (η i)
  let u := fun (η : Fin m → Bool) (w : Fin m → E) (i : Fin m) ↦
    if η i then J (w i) else w i
  let l := if σ k then Complex.I else -Complex.I
  rw [mixedComponent_apply,mixedComponent_apply,Finset.mul_sum]
  refine Fintype.sum_equiv (Involutive.toPerm τ hτ) _ _ fun η ↦ ?_
  change c η * (T (u η (update v k (J (v k)))) : ℂ) =
    l * (c (τ η) * (T (u (τ η) v) : ℂ))
  let r : ℝ := if η k then -1 else 1
  have hv : u η (update v k (J (v k))) =
      update (u (τ η) v) k (r • u (τ η) v k) := by
    refine eq_update_iff.mpr ⟨?_,?_⟩
    · simp only [u,r,τ,update_self]
      cases η k <;> simp [hJJ]
    intro i hi
    simp only [u,τ,update_of_ne hi]
  have hc : c η * (r : ℂ) = l * c (τ η) := by
    have he : (∏ i ∈ Finset.univ.erase k, mixedWeight (σ i) (τ η i)) =
        ∏ i ∈ Finset.univ.erase k, mixedWeight (σ i) (η i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [show τ η i = η i from update_of_ne (Finset.mem_erase.mp hi).1 _ _]
    dsimp only [c]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ mixedWeight (σ i) (τ η i))
        (Finset.mem_univ k),he,show τ η k = !η k from update_self _ _ _,
      mul_right_comm,← mul_assoc l]
    exact congrArg (· * _) (rotated_weight (σ k) (η k))
  rw [hv,T.map_update_smul,update_eq_self,smul_eq_mul,Complex.ofReal_mul,
    ← mul_assoc,hc,mul_assoc]

private theorem sum_weights (η : Fin m → Bool) :
    (∑ σ : Fin m → Bool, ∏ i, mixedWeight (σ i) (η i)) =
      if η = (fun _ ↦ false) then 1 else 0 := by
  rw [← Fintype.prod_sum (fun (i : Fin m) (s : Bool) ↦ mixedWeight s (η i))]
  split
  next h =>
    subst η
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    norm_num [mixedWeight]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hi' : η i = true := Bool.eq_true_of_not_eq_false hi
    rw [Fintype.sum_bool,hi']
    simp [mixedWeight,neg_div]

/-- The sum over all projected types recovers the original real tensor
on all tuples of real vectors. No positivity assumption is needed. -/
theorem sum_mixedComponent (J : E →L[ℝ] E) (T : Ten(m)) (v : Fin m → E) :
    (∑ σ : Fin m → Bool, mixedComponent J σ T v) = (T v : ℂ) := by
  simp_rw [mixedComponent_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,sum_weights]
  simp [ite_mul]

end KAWA.RealChart
