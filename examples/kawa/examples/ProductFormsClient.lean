module

import ProductRicci
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.SphereProduct

open Matrix Complex Set
open scoped Manifold ContDiff ComplexOrder
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1100000

assert_no_sorry KAWA.SphereProduct.fsPull
#print axioms KAWA.SphereProduct.fsPull
assert_no_sorry KAWA.SphereProduct.fsPull_apply
#print axioms KAWA.SphereProduct.fsPull_apply
assert_no_sorry KAWA.SphereProduct.fsPull_local
#print axioms KAWA.SphereProduct.fsPull_local
assert_no_sorry KAWA.SphereProduct.fsPull_matrix
#print axioms KAWA.SphereProduct.fsPull_matrix
assert_no_sorry KAWA.SphereProduct.product_metricMatrix
#print axioms KAWA.SphereProduct.product_metricMatrix
assert_no_sorry KAWA.SphereProduct.product_det
#print axioms KAWA.SphereProduct.product_det
assert_no_sorry KAWA.SphereProduct.product_kahler
#print axioms KAWA.SphereProduct.product_kahler
assert_no_sorry KAWA.SphereProduct.prod_kahler
#print axioms KAWA.SphereProduct.prod_kahler
assert_no_sorry KAWA.SphereProduct.product_ricci
#print axioms KAWA.SphereProduct.product_ricci
assert_no_sorry KAWA.SphereProduct.prod_ricci
#print axioms KAWA.SphereProduct.prod_ricci

example (i : Fin 2) (e : Chart 2 S) (z u v : V) :
    (fsPull i).val e z ![u,v] =
      Sphere.fubiniStudy.val (side e i) (coord i z) ![coord i u, coord i v] :=
  fsPull_apply i e z u v

example (i : Fin 2) (e : Chart 2 S) (z : V) :
    (fsPull i).val e z = localDDC (fun w : V ↦ Real.log (1 + ‖w i‖ ^ 2)) z :=
  fsPull_local i e z

example (i : Fin 2) (e : Chart 2 S) (z : V) :
    metricMatrix (fsPull i) e z =
      Matrix.single i i (((1 + ‖z i‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) :=
  fsPull_matrix i e z

example (r s : ℝ) (e : Chart 2 S) (z : V) :
    metricMatrix (r • fsPull 0 + s • fsPull 1) e z =
      Matrix.diagonal (fun i ↦ ((![r,s] i * (1 + ‖z i‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) :=
  product_metricMatrix r s e z

example (r s : ℝ) (e : Chart 2 S) (z : V) :
    (metricMatrix (r • fsPull 0 + s • fsPull 1) e z).det.re =
      r * s * ((1 + ‖z 0‖ ^ 2)⁻¹ ^ 2 * (1 + ‖z 1‖ ^ 2)⁻¹ ^ 2) :=
  product_det r s e z

example {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : IsKahler (r • fsPull 0 + s • fsPull 1) :=
  product_kahler hr hs

example {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ricciForm (r • fsPull 0 + s • fsPull 1) (product_kahler hr hs) =
      (2 : ℝ) • (fsPull 0 + fsPull 1) :=
  product_ricci hr hs

example : IsKahler (fsPull 0 + fsPull 1) := prod_kahler

example : ricciForm (fsPull 0 + fsPull 1) prod_kahler =
    (2 : ℝ) • (fsPull 0 + fsPull 1) := prod_ricci

example (b : ↥(closedForms 2 S)) (hb : IsKahler b) :
    (2 * Real.pi) • firstChernClass b hb =
      (2 : ℝ) • (classOf 2 S (fsPull 0) + classOf 2 S (fsPull 1)) := by
  rw [firstChernClass_eq hb prod_kahler, firstChernClass, prod_ricci,
    smul_inv_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), map_smul, map_add]

end KAWA.SphereProduct
