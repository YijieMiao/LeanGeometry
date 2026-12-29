module

import MixedContraction
import Mathlib.Util.AssertNoSorry

/-! Direct coordinate application to every slot of the derivative of a (1,1)-form. -/

namespace KAWA.OpenDomain
open RealChart
open scoped Manifold ContDiff Matrix.Norms.Elementwise
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {b : ↥(closedForms n X)}

open Complex
open scoped ComplexConjugate
assert_no_sorry mixedSize_sq_eq_contraction
#print axioms mixedSize_sq_eq_contraction
assert_no_sorry RealChart.mixedNorm_sq_eq_contraction
#print axioms RealChart.mixedNorm_sq_eq_contraction
assert_no_sorry RealChart.product_contraction
#print axioms RealChart.product_contraction
assert_no_sorry RealChart.coordinateComponent
#print axioms RealChart.coordinateComponent
assert_no_sorry RealChart.hermitianContraction
#print axioms RealChart.hermitianContraction

example (hb : IsKahler b) (g : ↥(closedForms n X)) (p q : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    let G := metricMatrix b e (e.val x)
    let σ := formSlots p q
    let T := covariantJet (christoffel (chartMetric b e)) (chartForm g e) (p+q) (e.val x)
    let F := fun a : Fin (2+(p+q)) → Fin n ↦
      mixedComponent (chartJ n) σ T (fun i ↦ Pi.single (a i) 1)
    ((mixedSize b g p q x ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ c, (∏ i, if σ i then G⁻¹ (a i) (c i) else G⁻¹ (c i) (a i)) * F a * conj (F c) :=
  mixedSize_sq_eq_contraction hb g p q e he

end KAWA.OpenDomain
