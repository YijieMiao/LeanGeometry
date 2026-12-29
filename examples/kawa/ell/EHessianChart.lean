module

public import EHolder
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # The local real Hessian in standard Euclidean coordinates

The disjoint union indexing real and imaginary components is reindexed by
a finite ordinal through a linear isometry. This preserves the exponent
and the Hölder constant for the entire real Hessian. -/

public section
noncomputable section
namespace KAWA.Elliptic

open Set Metric
open scoped ContDiff NNReal
set_option maxHeartbeats 1400000

private theorem reindex_hessian {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : D ≃ₗᵢ[ℝ] F) (g : F → ℝ) (x y : D) :
    ‖fderiv ℝ (fderiv ℝ (g ∘ A)) x - fderiv ℝ (fderiv ℝ (g ∘ A)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (A x) - fderiv ℝ (fderiv ℝ g) (A y)‖ := by
  have he (a v w : D) : fderiv ℝ (fderiv ℝ (g ∘ A)) a v w =
      fderiv ℝ (fderiv ℝ g) (A a) (A v) (A w) := by
    have h := A.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g
      uniqueDiffOn_univ (mem_univ (A.toContinuousLinearEquiv a)) 2
    simp only [preimage_univ, iteratedFDerivWithin_univ] at h
    have hh := congrArg (fun B ↦ B ![v,w]) h
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_two_apply, ContinuousLinearEquiv.coe_coe, Matrix.cons_val_zero,
      Matrix.cons_val_one] using! hh
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w ↦ ?_
  have h := (fderiv ℝ (fderiv ℝ g) (A x) - fderiv ℝ (fderiv ℝ g) (A y)).le_opNorm₂
    (A v) (A w)
  simpa only [sub_apply, he, A.norm_map] using h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- A local Hölder Hessian admits coordinates of positive real dimension
on an open neighborhood, with a single bound on all pairs of points. -/
theorem hessian_chart [NeZero n] (f : X → ℝ) (hh : LocallyHolderHessian n (1/2) f) (x : X) :
    ∃ (j : Chart n X) (m : ℕ)
      (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin n → ℂ)) (U : Set (EuclideanSpace ℝ (Fin m))),
      x ∈ j.val.source ∧ 1 ≤ m ∧ IsOpen U ∧ L.symm (j.val x) ∈ U ∧ MapsTo L U j.val.target ∧
      ∃ C : ℝ, ∀ y ∈ U, ∀ z ∈ U,
        ‖fderiv ℝ (fderiv ℝ (fun v ↦ f (j.val.symm (L v)))) y -
          fderiv ℝ (fderiv ℝ (fun v ↦ f (j.val.symm (L v)))) z‖ ≤ C * ‖y-z‖ ^ (1/2 : ℝ) := by
  obtain ⟨j,hj,r,hr,C,hL,hC⟩ := hh x
  let A : EuclideanSpace ℝ (Fin (n+n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm
  let L := A.toContinuousLinearEquiv.trans (realCoordinates n)
  let c := (realCoordinates n).symm (j.val x)
  let U := A ⁻¹' ball c r
  have hU : MapsTo A U (closedBall c r) := fun _ hy ↦ ball_subset_closedBall hy
  have hn := NeZero.pos n
  refine ⟨j,n+n,L,U,hj,by omega,isOpen_ball.preimage A.continuous,?_,
    fun y hy ↦ hL (hU hy), C, fun y hy z hz ↦ ?_⟩
  · change A (A.symm c) ∈ ball c r
    rw [A.apply_symm_apply]
    exact mem_ball_self hr
  let g := fun v ↦ f (j.val.symm (realCoordinates n v))
  apply (reindex_hessian A g y z).trans
  have hc := hC.dist_le (hU hy) (hU hz)
  rw [A.isometry.dist_eq,dist_eq_norm,dist_eq_norm] at hc
  simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hc

end KAWA.Elliptic
