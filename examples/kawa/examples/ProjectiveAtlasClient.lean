module

import ProjectiveTopology
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.Sphere

open Filter Set
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization
local notation "V" => (Fin 1 → ℂ)
local notation "P" => OnePoint ℂ

example : ConnectedSpace P := inferInstance
example : CompactSpace P := inferInstance
example : T2Space P := inferInstance
example : IsManifold 𝓘(ℂ, V) ω P := inferInstance

example : (achart V ((0 : ℂ) : P)).val.source = {OnePoint.infty}ᶜ := by
  rw [finite_at_zero, finite_source]

example (e : Chart 1 P) : e.val.target = univ ∧ (e = finite ∨ e = reciprocal) :=
  ⟨target_eq e, chart_cases e⟩

example (z : V) : finite.val.symm z = ↑(z 0) ∧
    projectiveHomeomorph (finite.val.symm z) =
      Projectivization.mk ℂ ![z 0,1] (by simp) ∧
    projectiveHomeomorph (reciprocal.val.symm z) =
      Projectivization.mk ℂ ![1,z 0] (by simp) :=
  ⟨finite_symm z,finite_homogeneous z,reciprocal_homogeneous z⟩

example (e f : Chart 1 P) (z : V) (h : e.val.symm z ∈ f.val.source) :
    (f.val (e.val.symm z) = z ∧ ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v = v) ∨
    (z 0 ≠ 0 ∧ f.val (e.val.symm z) 0 = (z 0)⁻¹ ∧
      ∀ v, (fderiv ℂ (f.val ∘ e.val.symm) z v) 0 = -(v 0) / (z 0)^2) :=
  Sphere.change e f z h

assert_no_sorry KAWA.Sphere.atInfinity
#print axioms KAWA.Sphere.atInfinity
assert_no_sorry KAWA.Sphere.continuous_atInfinity
#print axioms KAWA.Sphere.continuous_atInfinity
assert_no_sorry KAWA.Sphere.extV
#print axioms KAWA.Sphere.extV
assert_no_sorry KAWA.Sphere.finiteChart
#print axioms KAWA.Sphere.finiteChart
assert_no_sorry KAWA.Sphere.reciprocalChart
#print axioms KAWA.Sphere.reciprocalChart
assert_no_sorry KAWA.Sphere.instCharted
#print axioms KAWA.Sphere.instCharted
assert_no_sorry KAWA.Sphere.finite
#print axioms KAWA.Sphere.finite
assert_no_sorry KAWA.Sphere.reciprocal
#print axioms KAWA.Sphere.reciprocal
assert_no_sorry KAWA.Sphere.finite_source
#print axioms KAWA.Sphere.finite_source
assert_no_sorry KAWA.Sphere.finite_symm
#print axioms KAWA.Sphere.finite_symm
assert_no_sorry KAWA.Sphere.finite_at_zero
#print axioms KAWA.Sphere.finite_at_zero
assert_no_sorry KAWA.Sphere.chart_cases
#print axioms KAWA.Sphere.chart_cases
assert_no_sorry KAWA.Sphere.target_eq
#print axioms KAWA.Sphere.target_eq
assert_no_sorry KAWA.Sphere.transition
#print axioms KAWA.Sphere.transition
assert_no_sorry KAWA.Sphere.instManifold
#print axioms KAWA.Sphere.instManifold
assert_no_sorry KAWA.Sphere.change
#print axioms KAWA.Sphere.change
assert_no_sorry KAWA.Sphere.finite_homogeneous
#print axioms KAWA.Sphere.finite_homogeneous
assert_no_sorry KAWA.Sphere.reciprocal_homogeneous
#print axioms KAWA.Sphere.reciprocal_homogeneous
assert_no_sorry KAWA.Sphere.continuous_projective
#print axioms KAWA.Sphere.continuous_projective
assert_no_sorry KAWA.Sphere.continuous_projective_symm
#print axioms KAWA.Sphere.continuous_projective_symm
assert_no_sorry KAWA.Sphere.projectiveHomeomorph
#print axioms KAWA.Sphere.projectiveHomeomorph

end KAWA.Sphere
