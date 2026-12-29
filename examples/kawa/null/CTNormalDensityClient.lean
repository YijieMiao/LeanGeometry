module

import CTNormalDensity
import Mathlib.Util.AssertNoSorry

/-! # Transport a single chart witness to every nonempty open set -/

noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Topology Manifold
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))

variable {m n : ℕ} {Y X : Type*}
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X]
  (f : C^ω⟮J(m), Y; J(n), X⟯) [PreconnectedSpace Y]

example {y : Y} (hy : Function.Injective (mfderiv J(m) J(n) f y)) :
    IsOpen {z | Function.Injective (mfderiv J(m) J(n) f z)} ∧
    Dense {z | Function.Injective (mfderiv J(m) J(n) f z)} :=
  ⟨isOpen_injective_mfderiv f, dense_injective_mfderiv f hy⟩

example (e : Chart m Y) (d : Chart n X) {z : V(m)}
    (hz : z ∈ e.val.target) (hd : f (e.val.symm z) ∈ d.val.source)
    (L : V(n) →ₗ[ℂ] V(m))
    (hi : (LinearMap.toMatrix'
      (L.comp (fderiv ℂ (d.val ∘ f ∘ e.val.symm) z).toLinearMap)).det ≠ 0)
    {U : Set Y} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ y ∈ U, Function.Injective (mfderiv J(m) J(n) f y) := by
  have h := (injective_fderiv_chart_iff f e d hz hd).mp
    ((injective_iff_exists_projectedDet_ne_zero _).mpr ⟨L, hi⟩)
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy, hiy⟩ := mem_closure_iff.mp (dense_injective_mfderiv f h x) U ho hx
  exact ⟨y, hy, hiy⟩

assert_no_sorry injective_iff_exists_projectedDet_ne_zero
assert_no_sorry analyticAt_projectedDet_fderiv
assert_no_sorry mem_closure_injective_fderiv
assert_no_sorry injective_fderiv_chart_iff
assert_no_sorry isOpen_injective_mfderiv
assert_no_sorry isOpen_closure_injective_mfderiv
assert_no_sorry dense_injective_mfderiv

end KAWA.CT
