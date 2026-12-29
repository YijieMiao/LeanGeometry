module

public import MixedFrameType
public import MixedInvarianceChart

/-!
# Mixed components in a complex coordinate basis

The action of the complex structure in a slot determines the scalar law
in that slot. Expanding on the coordinate unit vectors then gives one
complex matrix entry per slot, conjugated exactly for a (0,1) slot.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Function Complex
open scoped ComplexConjugate

variable {m n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Ten" => (V [×m]→L[ℝ] ℝ)

/-- Holomorphic slots take the complex scalar itself. Antiholomorphic
slots take its conjugate. -/
@[expose] def twist (s : Bool) (z : ℂ) : ℂ := if s then z else conj z

private theorem twist_eq (s : Bool) (z : ℂ) :
    twist s z = z.re + z.im * (if s then I else -I) := by
  cases s
  · have h := congrArg (conj : ℂ → ℂ) (Complex.re_add_im z)
    change conj z = (z.re : ℂ) + z.im * (-I)
    simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] using h.symm
  exact (Complex.re_add_im z).symm

/-- Scalar multiplication in a single complex coordinate argument. -/
theorem mixedComponent_update_smul (σ : Fin m → Bool) (T : Ten)
    (v : Fin m → V) (k : Fin m) (z : ℂ) (w : V) :
    mixedComponent (chartJ n) σ T (update v k (z • w)) =
      twist (σ k) z * mixedComponent (chartJ n) σ T (update v k w) := by
  have he : z • w = z.re • w + z.im • chartJ n w := by
    rw [chartJ_apply, ← smul_one_smul ℂ z.re, ← smul_one_smul ℂ z.im,
      Complex.real_smul, Complex.real_smul,mul_one,mul_one,smul_smul,← add_smul,
      Complex.re_add_im]
  have hJ := mixedComponent_update_J (chartJ_sq (n := n)) σ T (update v k w) k
  rw [update_self,update_idem] at hJ
  rw [he,ContinuousMultilinearMap.map_update_add,ContinuousMultilinearMap.map_update_smul,
    ContinuousMultilinearMap.map_update_smul,hJ,Complex.real_smul,Complex.real_smul,
    twist_eq,add_mul,mul_assoc]

/-- Simultaneous multiplication by one scalar per argument. -/
theorem mixedComponent_smul (σ : Fin m → Bool) (T : Ten)
    (v : Fin m → V) (z : Fin m → ℂ) :
    mixedComponent (chartJ n) σ T (fun i ↦ z i • v i) =
      (∏ i, twist (σ i) (z i)) * mixedComponent (chartJ n) σ T v := by
  have h (s : Finset (Fin m)) :
      mixedComponent (chartJ n) σ T (s.piecewise (fun i ↦ z i • v i) v) =
        (∏ i ∈ s, twist (σ i) (z i)) * mixedComponent (chartJ n) σ T v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hv : update (s.piecewise (fun i ↦ z i • v i) v) k (v k) =
          s.piecewise (fun i ↦ z i • v i) v :=
        update_eq_self_iff.mpr (Finset.piecewise_eq_of_notMem _ _ _ hk).symm
      rw [Finset.piecewise_insert,mixedComponent_update_smul,hv,ih,Finset.prod_insert hk,
        mul_assoc]
  simpa using h Finset.univ

/-- The full expansion uses ordered tuples of coordinate unit vectors.
The formula allows repeated indices and the empty tuple. -/
theorem mixedComponent_expansion (σ : Fin m → Bool) (T : Ten) (v : Fin m → V) :
    mixedComponent (chartJ n) σ T v =
      ∑ a : Fin m → Fin n, (∏ i, twist (σ i) (v i (a i))) *
        mixedComponent (chartJ n) σ T (fun i ↦ Pi.single (a i) 1) := by
  let w := fun (i : Fin m) (j : Fin n) ↦ v i j • (Pi.single j (1 : ℂ) : V)
  have hw : v = (fun i ↦ ∑ j, w i j) := by
    funext i j
    simp [w,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [hw,ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ mixedComponent_smul σ T (fun i ↦ Pi.single (a i) 1)
    (fun i ↦ v i (a i))

end KAWA.RealChart
