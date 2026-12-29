module

import ProductAtlas
import Mathlib.Util.AssertNoSorry

/-! # Coordinate changes on the product and projection pullbacks -/

namespace KAWA.SphereProduct
open Set
open scoped Manifold ContDiff

local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)

example : IsManifold 𝓘(ℂ,V) ω S := inferInstance

example (e : Chart 2 S) : e.val.target = univ := target_eq e

example (e f : Chart 2 S) (z : V) (h : e.val.symm z ∈ f.val.source)
    (i : Fin 2) (v : V) :
    (fun _ : Fin 1 ↦ fderiv ℂ (f.val ∘ e.val.symm) z v i) =
      fderiv ℂ ((side f i).val ∘ (side e i).val.symm) (fun _ ↦ z i) (fun _ ↦ v i) :=
  coord_fderiv e f z h i v

example (e f : Chart 2 S) (z : V) (h : e.val.symm z ∈ f.val.source)
    (i : Fin 2) :
    (f.val (e.val.symm z) i = z i ∧ ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v i = v i) ∨
    (z i ≠ 0 ∧ f.val (e.val.symm z) i = (z i)⁻¹ ∧
      ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v i = -(v i) / (z i)^2) :=
  «change» e f z h i

example (α : ↥(closedForms 1 P)) (e f : Chart 2 S) (z : V)
    (h : e.val.symm z ∈ f.val.source) (i : Fin 2) (u v : V) :
    α.val (side e i) (coord i z) ![coord i u,coord i v] =
      α.val (side f i) (coord i (f.val (e.val.symm z)))
        ![coord i (fderiv ℂ (f.val ∘ e.val.symm) z u),
          coord i (fderiv ℂ (f.val ∘ e.val.symm) z v)] := by
  rw [coord_apply,projection_symm,coord_fderiv e f z h,coord_fderiv e f z h]
  exact α.property.2.2 (side e i) (side f i) (coord i z)
    (by rw [Sphere.target_eq]; trivial) (coord_mem e f z h i) _ _

end KAWA.SphereProduct

assert_no_sorry KAWA.SphereProduct.projection
#print axioms KAWA.SphereProduct.projection
assert_no_sorry KAWA.SphereProduct.coord
#print axioms KAWA.SphereProduct.coord
assert_no_sorry KAWA.SphereProduct.coordL
#print axioms KAWA.SphereProduct.coordL
assert_no_sorry KAWA.SphereProduct.coordL_apply
#print axioms KAWA.SphereProduct.coordL_apply
assert_no_sorry KAWA.SphereProduct.projection_continuous
#print axioms KAWA.SphereProduct.projection_continuous
assert_no_sorry KAWA.SphereProduct.productChart
#print axioms KAWA.SphereProduct.productChart
assert_no_sorry KAWA.SphereProduct.instCharted
#print axioms KAWA.SphereProduct.instCharted
assert_no_sorry KAWA.SphereProduct.side
#print axioms KAWA.SphereProduct.side
assert_no_sorry KAWA.SphereProduct.productChart_side
#print axioms KAWA.SphereProduct.productChart_side
assert_no_sorry KAWA.SphereProduct.target_eq
#print axioms KAWA.SphereProduct.target_eq
assert_no_sorry KAWA.SphereProduct.projection_symm
#print axioms KAWA.SphereProduct.projection_symm
assert_no_sorry KAWA.SphereProduct.coord_apply
#print axioms KAWA.SphereProduct.coord_apply
assert_no_sorry KAWA.SphereProduct.coord_mem
#print axioms KAWA.SphereProduct.coord_mem
assert_no_sorry KAWA.SphereProduct.coord_transition
#print axioms KAWA.SphereProduct.coord_transition
assert_no_sorry KAWA.SphereProduct.transition_smooth
#print axioms KAWA.SphereProduct.transition_smooth
assert_no_sorry KAWA.SphereProduct.instManifold
#print axioms KAWA.SphereProduct.instManifold
assert_no_sorry KAWA.SphereProduct.coord_fderiv
#print axioms KAWA.SphereProduct.coord_fderiv
assert_no_sorry KAWA.SphereProduct.«change»
#print axioms KAWA.SphereProduct.«change»
