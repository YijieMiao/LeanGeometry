module

public import IntrinsicOrderMetric
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Pointwise real tensor norm in a background metric

The sum of squared components runs over all ordered tuples of directions,
including repeated indices. Orthogonal frames exist at each positive
symmetric pairing and yield the same value in every rank.
-/

public section
noncomputable section
namespace KAWA.RealChart
open Function Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local notation "I" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis I ℝ E
local notation "Ten(" n ")" => (E [×n]→L[ℝ] ℝ)

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

/-- Existence of an orthonormal basis for the given positive symmetric
pairing, independently of the coordinate norm on E. -/
theorem exists_metric_frame (h : ∀ u v, b u v = b v u) (hp : ∀ v ≠ 0, 0 < b v v) :
    ∃ e : Frame, ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0 := by
  let C : LinearMap.BilinForm ℝ E :=
    (LinearMap.toContinuousLinearMap.symm : (E →L[ℝ] ℝ) ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ)).toLinearMap.comp
      b.toLinearMap
  let := invertibleOfNonzero (show (2 : ℝ) ≠ 0 by norm_num)
  obtain ⟨v,hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := C) ⟨h⟩
  let w : I → ℝˣ := fun i ↦ Units.mk0 (Real.sqrt (b (v i) (v i)))⁻¹
    (by have := hp _ (v.ne_zero i); positivity)
  refine ⟨v.unitsSMul w, fun i j ↦ ?_⟩
  rw [Module.Basis.unitsSMul_apply,Module.Basis.unitsSMul_apply]
  change b ((Real.sqrt (b (v i) (v i)))⁻¹ • v i)
    ((Real.sqrt (b (v j) (v j)))⁻¹ • v j) = _
  rw [map_smul b,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have hi := hp _ (v.ne_zero i)
    rw [ite_eq_left rfl,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hi.le,inv_mul_cancel₀ hi.ne']
  · have he : b (v i) (v j) = 0 := hv hij
    rw [he,mul_zero,mul_zero,ite_eq_right hij]

/-- The square root of the sum of all squared components. The basis
will be orthonormal for the metric whose tensor norm is desired. -/
@[expose] def frameNorm (e : Frame) (T : Ten(m)) : ℝ :=
  Real.sqrt (∑ a : Fin m → I, T (e ∘ a) ^ 2)

private theorem parseval (hp : ∀ v ≠ 0, 0 < b v v)
    (e : Frame) (he : ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0) (l : E →L[ℝ] ℝ) :
    (∑ i, l (e i) ^ 2) = l (b.inverse l) := by
  let v := b.inverse l
  have hv : b v = l := ((positive_invertible hp).inverse_apply_eq.mp rfl).symm
  have h (i : I) : e.repr v i = l (e i) := by
    have heq := congrArg (fun x : E ↦ b x (e i)) (e.sum_repr v)
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,hv] at heq
    exact heq
  have hsum := congrArg l (e.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul,h,← sq] at hsum
  exact hsum

omit [FiniteDimensional ℝ E] in
private theorem components_succ (e : Frame) (T : Ten(m+1)) :
    (∑ a : Fin (m+1) → I, T (e ∘ a) ^ 2) =
      ∑ i : I, ∑ a : Fin m → I, T.curryLeft (e i) (e ∘ a) ^ 2 := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) ↦ I)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  change T (e ∘ Fin.cons i a) ^ 2 = _
  rw [Fin.comp_cons]
  rfl

private theorem components_eq (hp : ∀ v ≠ 0, 0 < b v v)
    (e f : Frame) (he : ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j : I, b (f i) (f j) = if i = j then 1 else 0) (T : Ten(m)) :
    (∑ a : Fin m → I, T (e ∘ a) ^ 2) = ∑ a : Fin m → I, T (f ∘ a) ^ 2 := by
  induction m with
  | zero =>
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : e ∘ a = f ∘ a := funext fun i ↦ Fin.elim0 i
    rw [ha]
  | succ m ih =>
    rw [components_succ,components_succ]
    have h (i : I) := ih (T.curryLeft (e i))
    simp_rw [h]
    refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let l : E →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ T.curryLeft v (f ∘ a)
        map_add' := by intros; rw [map_add,add_apply]
        map_smul' := by intros; rw [map_smul,smul_apply]; rfl }
    exact (parseval hp e he l.toContinuousLinearMap).trans
      (parseval hp f hf l.toContinuousLinearMap).symm

/-- Independence of the choice of orthonormal frame, at every tensor rank. -/
theorem frameNorm_eq (hp : ∀ v ≠ 0, 0 < b v v)
    (e f : Frame) (he : ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j : I, b (f i) (f j) = if i = j then 1 else 0) (T : Ten(m)) :
    frameNorm e T = frameNorm f T :=
  congrArg Real.sqrt (components_eq hp e f he hf T)

/-- The invariant Hilbert norm of a real covariant tensor at a point. -/
@[expose] def metricNorm (b : E →L[ℝ] E →L[ℝ] ℝ) (T : Ten(m)) : ℝ := by
  classical
  exact if h : ∃ e : Frame, ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0
    then frameNorm h.choose T else 0

/-- Evaluation of the invariant norm in any orthonormal frame. -/
theorem metricNorm_eq (hp : ∀ v ≠ 0, 0 < b v v)
    (e : Frame) (he : ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0) (T : Ten(m)) :
    metricNorm b T = frameNorm e T := by
  have h : ∃ e : Frame, ∀ i j : I, b (e i) (e j) = if i = j then 1 else 0 := ⟨e,he⟩
  rw [metricNorm,dite_eq_left h]
  exact frameNorm_eq hp _ _ h.choose_spec he T

variable {U K : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- Compactness gives one bound, in the coordinate norm, on all
unit vectors for the background metric as the point varies. -/
theorem exists_metric_unit_bound (hk : IsCompact K) (hg : ContinuousOn g K)
    (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < g x v v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ v, g x v v = 1 → ‖v‖ ≤ L := by
  let S := K ×ˢ sphere (0 : E) 1
  have hs : MapsTo Prod.fst S K := fun _ h ↦ h.1
  have hc : ContinuousOn (fun p : E × E ↦ g p.1 p.2 p.2) S :=
    ((hg.comp continuousOn_fst hs).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  obtain ⟨c,hc₀,hc'⟩ := (hk.prod (isCompact_sphere _ _)).exists_forall_le' hc
    (a := (0 : ℝ)) (fun p h ↦ hp _ h.1 _ (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp h.2).trans_ne one_ne_zero)))
  refine ⟨Real.sqrt (1 / c),Real.sqrt_nonneg _,fun x hx v hv ↦ ?_⟩
  by_cases h : v = 0
  · simpa only [h,norm_zero] using Real.sqrt_nonneg (1 / c)
  have hd : c ≤ g x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
    hc' (x,‖v‖⁻¹ • v) ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) h)⟩
  have hscale (u : E) : g x (‖v‖ • u) (‖v‖ • u) = ‖v‖ ^ 2 * g x u u := by
    rw [map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  have hu := mul_le_mul_of_nonneg_left hd (sq_nonneg ‖v‖)
  rw [← hscale,smul_inv_smul₀ (norm_ne_zero_iff.mpr h),hv] at hu
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),le_div_iff₀ hc₀]
  exact hu

omit [FiniteDimensional ℝ E] in
/-- Bound by the operator norm with the explicit number of components. -/
theorem frameNorm_le (e : Frame) (T : Ten(m)) {L : ℝ} (hL : 0 ≤ L) (he : ∀ i, ‖e i‖ ≤ L) :
    frameNorm e T ≤ Real.sqrt (Fintype.card (Fin m → I) : ℝ) * L^m * ‖T‖ := by
  calc
    frameNorm e T ≤ Real.sqrt (∑ _ : Fin m → I, (‖T‖ * L^m)^2) := by
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (T.le_opNorm_mul_pow_of_le (m := e ∘ a) ((pi_norm_le_iff_of_nonneg hL).mpr
          fun i ↦ he (a i))) 2
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      ring

end KAWA.RealChart
