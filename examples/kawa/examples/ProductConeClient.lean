module

import ProductCone
import Mathlib.Util.AssertNoSorry

/-! # The Kähler cone in the plane of the two pullback classes -/

namespace KAWA.SphereProduct
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "u" => classOf 2 S (fsPull 0)
local notation "v" => classOf 2 S (fsPull 1)

example (r s : ℝ) : r • u + s • v ∈ kahlerCone 2 S ↔ 0 < r ∧ 0 < s :=
  product_cone_iff r s

example (r s : ℝ) : r • u + s • v = 0 ↔ r = 0 ∧ s = 0 :=
  product_class_eq_zero_iff r s

example (r s t q : ℝ) (h : r • u + s • v = t • u + q • v) : r = t ∧ s = q := by
  have he : (r,s) = (t,q) := product_class_injective h
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

example : LinearIndependent ℝ (fun i : Fin 2 ↦ classOf 2 S (fsPull i)) :=
  pull_linearIndependent

example (r : ℝ) : r • u ∉ kahlerCone 2 S := by
  simpa only [zero_smul,add_zero] using
    mt (product_cone_iff r 0).mp (fun h ↦ lt_irrefl _ h.2)

end KAWA.SphereProduct

assert_no_sorry KAWA.exists_positive_diagonal
#print axioms KAWA.exists_positive_diagonal
assert_no_sorry KAWA.SphereProduct.positive_coefficients
#print axioms KAWA.SphereProduct.positive_coefficients
assert_no_sorry KAWA.SphereProduct.quadrant_independent
#print axioms KAWA.SphereProduct.quadrant_independent
assert_no_sorry KAWA.SphereProduct.product_cone_iff
#print axioms KAWA.SphereProduct.product_cone_iff
assert_no_sorry KAWA.SphereProduct.product_class_eq_zero_iff
#print axioms KAWA.SphereProduct.product_class_eq_zero_iff
assert_no_sorry KAWA.SphereProduct.product_class_injective
#print axioms KAWA.SphereProduct.product_class_injective
assert_no_sorry KAWA.SphereProduct.pull_linearIndependent
#print axioms KAWA.SphereProduct.pull_linearIndependent
