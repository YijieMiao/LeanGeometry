module

import ProductCross
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.SphereProduct
open Filter Set Complex Matrix
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)

example (a : ↥(closedForms 2 S)) (e : Chart 2 S) (y : ℂ)
    (h : ∀ z, metricMatrix a e z 0 0 = 0) :
    Differentiable ℂ (fun x : ℂ ↦ metricMatrix a e ![x,y] 1 0) ∧
      Tendsto (fun x : ℂ ↦ metricMatrix a e ![x,y] 1 0) (cocompact ℂ) (𝓝 0) :=
  ⟨cross_entire e h y,cross_tendsto a e y⟩

example (a : ↥(closedForms 2 S))
    (h : ∀ (e : Chart 2 S) z (i : Fin 2), metricMatrix a e z i i = 0) : a = 0 :=
  zero_of_diag a h

/-- Agreement on the two diagonal coefficients suffices for equality of
closed real forms on the product. -/
example (a b : ↥(closedForms 2 S))
    (h : ∀ (e : Chart 2 S) z (i : Fin 2),
      metricMatrix a e z i i = metricMatrix b e z i i) : a = b := by
  apply sub_eq_zero.mp
  apply zero_of_diag
  intro e z i
  rw [sub_eq_add_neg,← neg_one_smul ℝ b,metricMatrix_add,metricMatrix_smul,
    Matrix.add_apply,Matrix.smul_apply,h,neg_one_smul,add_neg_cancel]

assert_no_sorry KAWA.SphereProduct.cross_cauchy_riemann
#print axioms KAWA.SphereProduct.cross_cauchy_riemann
assert_no_sorry KAWA.SphereProduct.cross_entire
#print axioms KAWA.SphereProduct.cross_entire
assert_no_sorry KAWA.SphereProduct.switch_first
#print axioms KAWA.SphereProduct.switch_first
assert_no_sorry KAWA.SphereProduct.cross_inversion
#print axioms KAWA.SphereProduct.cross_inversion
assert_no_sorry KAWA.SphereProduct.cross_tendsto
#print axioms KAWA.SphereProduct.cross_tendsto
assert_no_sorry KAWA.SphereProduct.cross_zero
#print axioms KAWA.SphereProduct.cross_zero
assert_no_sorry KAWA.SphereProduct.zero_of_diag
#print axioms KAWA.SphereProduct.zero_of_diag

end KAWA.SphereProduct
