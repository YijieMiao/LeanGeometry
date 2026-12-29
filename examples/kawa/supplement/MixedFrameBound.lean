module

public import MixedFrame
import all IntrinsicOrderFrame
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field

/-!
# Contraction of the mixed Hilbert norm

Each term in the projected tensor has the same sum of squared real
components because the frame in each slot is orthonormal, independently
of the other slots. The squared norm of their complex average is no
greater than the average of these squares.
-/

public section
noncomputable section
namespace KAWA.RealChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
local notation "Ten(" n ")" => (E [×n]→L[ℝ] ℝ)
variable [FiniteDimensional ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ} {J : E →L[ℝ] E}
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis Idx ℝ E

private theorem slots_sq (hp : ∀ v ≠ 0, 0 < b v v)
    (e : Frame) (he : ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0)
    (T : Ten(m)) (f : Fin m → Frame)
    (hf : ∀ k, ∀ i j : Idx, b (f k i) (f k j) = if i = j then 1 else 0) :
    (∑ a : Fin m → Idx, T (fun k ↦ f k (a k)) ^ 2) = ∑ a : Fin m → Idx, T (e ∘ a) ^ 2 := by
  induction m with
  | zero =>
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : (fun k ↦ f k (a k)) = e ∘ a := funext fun k ↦ Fin.elim0 k
    rw [ha]
  | succ m ih =>
    calc
      _ = ∑ i : Idx, ∑ a : Fin m → Idx, T.curryLeft (f 0 i) (e ∘ a) ^ 2 := by
        rw [← (Fin.consEquiv (fun _ : Fin (m+1) ↦ Idx)).sum_comp,Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ih (T.curryLeft (f 0 i)) (fun k ↦ f k.succ) (fun k ↦ hf k.succ)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change T (fun k ↦ f k (Fin.cons (α := fun _ : Fin (m+1) ↦ Idx) i a k)) ^ 2 = _
        have ha : (fun k ↦ f k (Fin.cons (α := fun _ : Fin (m+1) ↦ Idx) i a k)) =
            Fin.cons (α := fun _ : Fin (m+1) ↦ E) (f 0 i) (fun k : Fin m ↦ f k.succ (a k)) := by
          funext k
          cases k using Fin.cases <;> simp
        rw [ha]
        rfl
      _ = _ := by
        rw [components_succ]
        refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        let l : E →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ T.curryLeft v (e ∘ a)
            map_add' := by intros; rw [map_add,add_apply]
            map_smul' := by intros; rw [map_smul,smul_apply]; rfl }
        exact (parseval hp (f 0) (hf 0) l.toContinuousLinearMap).trans
          (parseval hp e he l.toContinuousLinearMap).symm

private theorem rotated_slots_sq (hp : ∀ v ≠ 0, 0 < b v v)
    (e : Frame) (he : ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0)
    (hJ : ∀ u v, b (J u) (J v) = b u v) (hJJ : ∀ v, J (J v) = -v)
    (T : Ten(m)) (η : Fin m → Bool) :
    (∑ a : Fin m → Idx, T (fun k ↦ if η k then J (e (a k)) else e (a k)) ^ 2) =
       ∑ a : Fin m → Idx, T (e ∘ a) ^ 2 := by
  let U : E ≃ₗ[ℝ] E :=
    { J.toLinearMap with
      invFun := fun v ↦ -J v
      left_inv := fun v ↦ by change -J (J v) = v; rw [hJJ,neg_neg]
      right_inv := fun v ↦ by change J (-J v) = v; rw [map_neg,hJJ,neg_neg] }
  let f : Fin m → Frame := fun k ↦ if η k then e.map U else e
  have hf (k : Fin m) (i j : Idx) : b (f k i) (f k j) = if i = j then 1 else 0 := by
    dsimp only [f]
    cases η k
    · exact he i j
    exact (hJ _ _).trans (he i j)
  rw [← slots_sq hp e he T f hf]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : (fun k ↦ if η k then J (e (a k)) else e (a k)) = fun k ↦ f k (a k) := by
    funext k
    dsimp only [f]
    cases η k <;> rfl
  rw [ha]

private theorem weight_norm (σ η : Fin m → Bool) :
    ‖∏ i, mixedWeight (σ i) (η i)‖ = 1 / (Fintype.card (Fin m → Bool) : ℝ) := by
  have hw (s r : Bool) : ‖mixedWeight s r‖ = (1 : ℝ) / 2 := by
    cases s <;> cases r <;> simp [mixedWeight]
  rw [norm_prod]
  simp [hw]

omit [FiniteDimensional ℝ E] in
private theorem component_sq (J : E →L[ℝ] E) (σ : Fin m → Bool) (T : Ten(m))
    (v : Fin m → E) :
    ‖mixedComponent J σ T v‖ ^ 2 ≤
      (∑ η : Fin m → Bool, T (fun i ↦ if η i then J (v i) else v i) ^ 2) /
        (Fintype.card (Fin m → Bool) : ℝ) := by
  let r := fun η : Fin m → Bool ↦ T (fun i ↦ if η i then J (v i) else v i)
  calc
    _ ≤ ((∑ η, |r η|) / (Fintype.card (Fin m → Bool) : ℝ)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [mixedComponent_apply,Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
      rw [norm_mul,weight_norm,Complex.norm_real,Real.norm_eq_abs,one_div,div_eq_inv_mul]
    _ ≤ _ := by
      simpa only [Finset.card_univ,sq_abs,r] using
        (sum_div_card_sq_le_sum_sq_div_card (s := Finset.univ) (f := fun η ↦ |r η|))

/-- The projection onto any prescribed sequence of slot types is a
contraction for the full component Hilbert norm in an orthonormal frame. -/
theorem mixedFrameNorm_le (hp : ∀ v ≠ 0, 0 < b v v)
    (e : Frame) (he : ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0)
    (hJ : ∀ u v, b (J u) (J v) = b u v) (hJJ : ∀ v, J (J v) = -v)
    (σ : Fin m → Bool) (T : Ten(m)) :
    mixedFrameNorm e J σ T ≤ frameNorm e T := by
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum fun a _ ↦ component_sq J σ T (e ∘ a)).trans ?_
  simp only [Function.comp_apply]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [rotated_slots_sq hp e he hJ hJJ T]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

/-- The mixed tensor norm is bounded by the intrinsic real tensor norm
with constant one, uniformly over rank, dimension and the choice of type. -/
theorem mixedNorm_le (h : ∀ u v, b u v = b v u) (hp : ∀ v ≠ 0, 0 < b v v)
    (hJ : ∀ u v, b (J u) (J v) = b u v) (hJJ : ∀ v, J (J v) = -v)
    (σ : Fin m → Bool) (T : Ten(m)) :
    mixedNorm b J σ T ≤ metricNorm b T := by
  have hf := exists_metric_frame h hp
  rw [mixedNorm,dite_eq_left hf,metricNorm_eq hp _ hf.choose_spec]
  exact mixedFrameNorm_le hp _ hf.choose_spec hJ hJJ σ T

end KAWA.RealChart
