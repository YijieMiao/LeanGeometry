module

public import WeightedLower
public import CompactWholeBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption on a compactly supported parabolic system

We take the maximum of the actual Hessian and time derivative before
estimating either of them. The right-hand side can grow with the square
root of the parabolic Lipschitz constant of the gradient. The resulting
constant is independent of the solution and its initial derivative bounds.
-/

public section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped NNReal ENNReal Topology
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1024

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "Q(" t ")" => parabolicCylinder J(t) (univ : Set EU)
local notation "H(" u "," t "," x ")" => fderiv ℝ (fderiv ℝ (u t)) x

private theorem absorb_root (Z P : ℝ≥0) (h : Z ≤ P*(1 + NNReal.sqrt (5*Z))) :
    Z ≤ 2*P + 5*P^2 := by
  have hs := NNReal.sq_sqrt (5*Z)
  rw [← NNReal.coe_le_coe] at h ⊢
  have hs' := congrArg NNReal.toReal hs
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_one] at h hs' ⊢
  nlinarith only [h,hs',sq_nonneg ((NNReal.sqrt (5*Z) : ℝ) - 5*(P : ℝ))]

omit [Nonempty n] [DecidableEq n] in
private theorem lap_bound (A : M) (D : EU →L[ℝ] EU →L[ℝ] W) {B : ℝ}
    (hb : ∀ i j, |A i j| ≤ B) :
    ‖matrixLap A D‖ ≤ (Fintype.card n : ℝ)^2 * B * ‖D‖ := by
  let e := EuclideanSpace.basisFun n ℝ
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : n, ∑ _j : n, B * ‖D‖ := by
      refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hh := (D (e i)).le_opNorm (e j)
      rw [e.norm_eq_one, mul_one] at hh
      have he := D.le_opNorm (e i)
      rw [e.norm_eq_one, mul_one] at he
      exact mul_le_mul (hb i j) (hh.trans he) (norm_nonneg _)
        ((abs_nonneg _).trans (hb i j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [Nonempty n] [DecidableEq n] in
private theorem jet_maximum {T : ℝ≥0} (u v : ℝ → EU → W)
    (x : EU) (R : ℝ≥0)
    (hsupp : ∀ t ∈ J(T), tsupport (u t) ⊆ Metric.ball x (R : ℝ))
    (hs : ∀ t ∈ J(T), ∀ y ∈ Metric.closedBall x (R : ℝ), ContDiffAt ℝ 2 (u t) y)
    (ht : ∀ t ∈ J(T), ∀ y ∈ Metric.closedBall x (R : ℝ),
      HasDerivWithinAt (fun r ↦ u r y) (v t y) J(T) t)
    (hc : ContinuousOn (fun p : ℝ × EU ↦ (H(u,p.1,p.2), v p.1 p.2))
      (J(T) ×ˢ Metric.closedBall x (R : ℝ))) :
    ∃ Z : ℝ≥0, LipschitzOnWith (5*Z) (fun p ↦ fderiv ℝ (u p.time) p.space) Q(T) ∧
      ∃ t ∈ J(T), ∃ y ∈ Metric.closedBall x (R : ℝ),
        (Z : ℝ) = max ‖H(u,t,y)‖ ‖v t y‖ := by
  classical
  let S := Metric.closedBall x (R : ℝ)
  obtain ⟨⟨s,y⟩,hp,hm⟩ := (isCompact_Icc.prod (isCompact_closedBall x (R : ℝ))).exists_isMaxOn
    ⟨(0,x), ⟨le_rfl,T.coe_nonneg⟩, Metric.mem_closedBall_self R.coe_nonneg⟩ hc.norm
  let Z : ℝ≥0 := ⟨‖(H(u,s,y), v s y)‖, norm_nonneg _⟩
  refine ⟨Z, ?_, s, hp.1, y, hp.2, Prod.norm_def _⟩
  let w := fun t z ↦ if z ∈ S then v t z else 0
  apply whole_gradient_lipschitz (T := T) (u := u) (v := w)
  intro p h
  have ht' := h.1
  by_cases hz : p.space ∈ S
  · have he : max ‖H(u,p.time,p.space)‖ ‖v p.time p.space‖ ≤ (Z : ℝ) := by
      rw [← Prod.norm_def (H(u,p.time,p.space),v p.time p.space)]
      have hh := hm (show (p.time,p.space) ∈ J(T) ×ˢ S from ⟨ht',hz⟩)
      change ‖(H(u,p.time,p.space),v p.time p.space)‖ ≤ ‖(H(u,s,y),v s y)‖ at hh
      exact hh
    simp only [w, ite_eq_left hz]
    exact ⟨hs _ ht' _ hz, ht _ ht' _ hz, max_le_iff.mp he⟩
  · have he (s : ℝ) (h' : s ∈ J(T)) : u s =ᶠ[𝓝 p.space] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hp' ↦
        hz (Metric.ball_subset_closedBall (hsupp s h' hp')))
    simp only [w, ite_eq_right hz]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq (he _ ht'),
      (hasDerivWithinAt_const _ _ (0 : W)).congr (fun t h' ↦ (he t h').eq_of_nhds)
        (he _ ht').eq_of_nhds, ?_, by simp⟩
    rw [((he _ ht').fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp

/-- Absorb a square-root dependence of the source on the gradient of a
supported solution without supplying any numerical Hessian bound. -/
theorem uniform_sublinear_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ B C : ℝ≥0, ∃ H : ℝ≥0, ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ p ∈ cylinder x R T, ∀ i j, |a p.time p.space i j| ≤ B) →
      (∀ i j, Controlled (1/2) D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ J(T), tsupport (u t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (cylinder x R T) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      ContinuousOn (fun p : ℝ × EU ↦
        (H(u,p.1,p.2), matrixLap (a p.1 p.2) H(u,p.1,p.2) + f p.1 p.2))
        (J(T) ×ˢ Metric.closedBall x (R : ℝ)) →
      (∀ L : ℝ≥0, LipschitzOnWith L (fun p ↦ fderiv ℝ (u p.time) p.space) (cylinder x R T) →
        Controlled (1/2) (C*(1 + NNReal.sqrt L)) (cylinder x R T) (fun p ↦ f p.time p.space)) →
      LipschitzOnWith H (fun p ↦ fderiv ℝ (u p.time) p.space) Q(T) ∧
      Controlled (1/2) H (cylinder x R T) (fun p ↦ H(u,p.time,p.space)) := by
  obtain ⟨D,hD,H,hH⟩ := compact_whole_ball_hessian K hc hK
    (α := 1/2) (by norm_num) (by norm_num)
  refine ⟨D,hD,?_⟩
  intro B C
  let W₀ : ℝ≥0 := (Fintype.card n : ℝ≥0)^2 * B
  let P := ((1+W₀)*H + 1)*C
  let Z₀ := 2*P + 5*P^2
  refine ⟨5*Z₀ + H*(C*(1 + NNReal.sqrt (5*Z₀))),?_⟩
  intro x R T hT hT' A hA a hap hab had F _ _ u f hz hs hc' he hcont hf
  let v := fun t y ↦ matrixLap (a t y) H(u,t,y) + f t y
  obtain ⟨Z,hZ,t,ht,y,hy,hmax⟩ := jet_maximum (T := T) u v x R hs
    (fun t h y k ↦ (he (parabolicPoint t y) ⟨h,k⟩).1)
    (fun t h y k ↦ (he (parabolicPoint t y) ⟨h,k⟩).2) hcont
  have hsub : cylinder x R T ⊆ Q(T) := fun _ h ↦ ⟨h.1,mem_univ _⟩
  have hF := hf (5*Z) (hZ.mono hsub)
  have hj := hH x R T hT hT' A hA a hap had _ u f hz hs hc' he hF
  let b₀ := C*(1 + NNReal.sqrt (5*Z))
  have hY : Z ≤ P * (1 + NNReal.sqrt (5*Z)) := by
    have hj' : ‖H(u,t,y)‖ ≤ (↑(H*b₀) : ℝ) :=
      hj.1 (parabolicPoint t y) ⟨ht,mem_univ _⟩
    have hf' : ‖f t y‖ ≤ (b₀ : ℝ) := hF.1 (parabolicPoint t y) ⟨ht,hy⟩
    have hl : ‖matrixLap (a t y) H(u,t,y)‖ ≤ W₀ * ‖H(u,t,y)‖ := by
      simpa only [W₀,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast] using
        lap_bound (a t y) H(u,t,y) (hab (parabolicPoint t y) ⟨ht,hy⟩)
    have hv : ‖v t y‖ ≤ W₀ * (↑(H*b₀) : ℝ) + (b₀ : ℝ) :=
      (norm_add_le _ _).trans (add_le_add (hl.trans
        (mul_le_mul_of_nonneg_left hj' W₀.coe_nonneg)) hf')
    change Z ≤ (((1+W₀)*H+1)*C)*(1+NNReal.sqrt (5*Z))
    rw [mul_assoc, ← NNReal.coe_le_coe, hmax]
    change _ ≤ (↑(((1+W₀)*H+1)*b₀) : ℝ)
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one] at hv hj' ⊢
    apply max_le
    · linarith only [hj', b₀.coe_nonneg, show 0 ≤ (W₀ : ℝ)*H*b₀ by positivity]
    · linarith only [hv, show 0 ≤ (H : ℝ)*b₀ by positivity]
  have hZZ : Z ≤ Z₀ := absorb_root Z P hY
  refine ⟨hZ.weaken (le_add_of_le_of_nonneg (by gcongr) zero_le), hj.mono hsub ?_⟩
  apply le_add_of_nonneg_of_le zero_le
  gcongr

theorem compact_sublinear_hessian (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (B C : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∃ H : ℝ≥0, ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ p ∈ cylinder x R T, ∀ i j, |a p.time p.space i j| ≤ B) →
      (∀ i j, Controlled (1/2) D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ J(T), tsupport (u t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (cylinder x R T) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      ContinuousOn (fun p : ℝ × EU ↦
        (H(u,p.1,p.2), matrixLap (a p.1 p.2) H(u,p.1,p.2) + f p.1 p.2))
        (J(T) ×ˢ Metric.closedBall x (R : ℝ)) →
      (∀ L : ℝ≥0, LipschitzOnWith L (fun p ↦ fderiv ℝ (u p.time) p.space) (cylinder x R T) →
        Controlled (1/2) (C*(1 + NNReal.sqrt L)) (cylinder x R T) (fun p ↦ f p.time p.space)) →
      LipschitzOnWith H (fun p ↦ fderiv ℝ (u p.time) p.space) Q(T) ∧
      Controlled (1/2) H (cylinder x R T) (fun p ↦ H(u,p.time,p.space)) := by
  obtain ⟨D,hD,h⟩ := uniform_sublinear_hessian K hc hK
  exact ⟨D,hD,h B C⟩

end KAWA.Cutoff
