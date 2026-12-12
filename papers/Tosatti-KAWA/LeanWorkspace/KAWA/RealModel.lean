module

public import LeanWorkspace.KAWA.GlobalPotential
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A real Euclidean model for the charts in KAWA §2.1

The chart targets use the product norm on ℂⁿ. For Riemannian results requiring
a real inner product on the model vector space, transfer the model along the
identity on coordinates. The atlas on X and the scalar fields are unchanged.
-/

public section
namespace KAWA
open scoped ContDiff Manifold

noncomputable section

/-- Replace the product norm by the Euclidean norm, keeping every coordinate. -/
abbrev euclideanModelEquiv (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).symm

/-- The real Euclidean model on the original chart target. -/
abbrev realEuclideanModel (n : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℂ (Fin n)) (Fin n → ℂ) :=
  (𝓘(ℝ, Fin n → ℂ)).transContinuousLinearEquiv (euclideanModelEquiv n)

theorem realEuclideanModel_apply (n : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    realEuclideanModel n v i = v i := rfl

instance realEuclideanModel_boundaryless (n : ℕ) : (realEuclideanModel n).Boundaryless where
  range_eq_univ := by
    rw [realEuclideanModel, ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, Set.image_univ]
    exact (euclideanModelEquiv n).surjective.range_eq

theorem realEuclideanModel_finrank_ne_zero (n : ℕ) [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) :=
  ⟨(Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℂ (Fin n))).ne'⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

theorem realEuclideanModel_manifold [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] :
    IsManifold (realEuclideanModel n) ∞ X := by
  let := real_smooth_manifold (n := n) (X := X)
  infer_instance

/-- Smooth real functions are the same for both choices of real model. -/
@[expose] def smoothRealModelEquiv :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯ ≃ C^∞⟮realEuclideanModel n, X; ℝ⟯ where
  toFun f := ⟨f, (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (euclideanModelEquiv n)).2 f.contMDiff⟩
  invFun f := ⟨f, (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (euclideanModelEquiv n)).1 f.contMDiff⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem smoothRealModelEquiv_apply (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (x : X) :
    smoothRealModelEquiv f x = f x := rfl

theorem smoothRealModelEquiv_symm_apply (f : C^∞⟮realEuclideanModel n, X; ℝ⟯) (x : X) :
    (smoothRealModelEquiv (n := n) (X := X)).symm f x = f x := rfl

end
end KAWA
