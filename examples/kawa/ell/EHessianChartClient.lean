module

import EHessianChart
import EAugment
import Mathlib.Util.AssertNoSorry

/-! # The Hölder bound in real coordinates supplies the augmented equation -/

namespace KAWA.Elliptic
open Set DifferentialGeometry.Analysis.Schauder
open scoped ContDiff InnerProductSpace NNReal

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => Fin n → ℂ
local notation "E(" m ")" => EuclideanSpace ℝ (Fin m)

example (f : X → ℝ) (hh : LocallyHolderHessian n (1/2) f) (x : X) :
    ∃ (j : Chart n X) (m : ℕ) (L : E(m) ≃L[ℝ] (V)) (U : Set E(m)),
      x ∈ j.val.source ∧ 1 ≤ m ∧ IsOpen U ∧ L.symm (j.val x) ∈ U ∧ MapsTo L U j.val.target ∧
      ∃ C : ℝ, ∀ y ∈ U, ∀ z ∈ U,
        ‖fderiv ℝ (fderiv ℝ (fun v ↦ f (j.val.symm (L v)))) y -
          fderiv ℝ (fderiv ℝ (fun v ↦ f (j.val.symm (L v)))) z‖ ≤ C * ‖y-z‖ ^ (1/2 : ℝ) :=
  hessian_chart f hh x

example (f : X → ℝ) (hh : LocallyHolderHessian n (1/2) f) (x : X)
    (hs : ∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) :
    ∃ (j : Chart n X) (m : ℕ) (L : E(m) ≃L[ℝ] (V)) (U : Set E(m)),
      x ∈ j.val.source ∧ 1 ≤ m ∧ IsOpen U ∧ L.symm (j.val x) ∈ U ∧
      ∀ (l : ℕ) (_ : E(l) ≃L[ℝ] ((E(m) →L[ℝ] ℝ) × ℝ)),
        ∃ u : E(m) → E(l), isLocallyHolderCkAlpha 1 (1/2) u U ∧
          fderiv ℝ u (L.symm (j.val x)) = 0 ∧
          ∀ Z : Set E(m), Z ⊆ U → IsOpen Z → ContDiffOn ℝ ∞ u Z →
            ContDiffOn ℝ ∞ (fun v ↦ f (j.val.symm (L v))) Z := by
  obtain ⟨j,m,L,U,hx,hm,ho,hc,hL,h⟩ := hessian_chart f hh x
  refine ⟨j,m,L,U,hx,hm,ho,hc,fun l R ↦ ?_⟩
  have hf : ContDiffOn ℝ 2 (fun v ↦ f (j.val.symm (L v))) U :=
    fun y hy ↦ ((hs j _ (hL hy)).comp y L.contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨u,hu,hd,hr⟩ := augment_gradient ho (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (L.symm (j.val x)) R _ hf h
  refine ⟨u,hu,ContinuousLinearMap.ext fun v ↦ R.injective ?_,hr⟩
  rw [hd _ hc v]
  simp

assert_no_sorry KAWA.Elliptic.hessian_chart
#print axioms KAWA.Elliptic.hessian_chart

end KAWA.Elliptic
