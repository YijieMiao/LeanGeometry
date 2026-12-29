module

import CTNormalAnalytic
import CTNormalDensityAnalytic
import Mathlib.Util.AssertNoSorry

/-! # The proper analytic set of non-immersive points and its local equations -/

noncomputable section
namespace KAWA.CT
open Set Filter
open scoped ContDiff Topology Manifold
local notation "V(" d ")" => (Fin d → ℂ)
local notation "J(" d ")" => 𝓘(ℂ,V(d))

variable {m n : ℕ} {Y X : Type*}
  [TopologicalSpace Y] [ChartedSpace V(m) Y] [IsManifold J(m) ω Y]
  [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold J(n) ω X]
  [T2Space Y] [CompactSpace Y]
  (f : C^ω⟮J(m), Y; J(n), X⟯)

example (x : Y) :
    ∃ (N : ℕ) (_ : 0 < N) (g : Fin N → Y → ℂ),
      ∀ᶠ y in 𝓝 x, (∀ i, MDifferentiableAt J(m) 𝓘(ℂ,ℂ) (g i) y) ∧
        (¬ Function.Injective (mfderiv J(m) J(n) f y) ↔ ∀ i, g i y = 0) :=
  analytic_equations (analytic_noninjective_mfderiv f) x

example [PreconnectedSpace Y] {y : Y}
    (hy : Function.Injective (mfderiv J(m) J(n) f y)) :
    let A := {z | ¬ Function.Injective (mfderiv J(m) J(n) f z)}
    IsAnalyticSubvariety V(m) A ∧ interior A = ∅ ∧ Dense Aᶜ := by
  intro A
  have h := analytic_noninjective_mfderiv f
  have hp : A ≠ univ := fun he ↦ (show y ∈ A by rw [he]; trivial) hy
  exact ⟨h, interior_eq_empty_of_analytic h hp, dense_compl_analytic h hp⟩

assert_no_sorry eqOn_zero_of_differentiableOn_convex
assert_no_sorry analytic_equations
assert_no_sorry isClosed_interior_analytic
assert_no_sorry interior_eq_empty_of_analytic
assert_no_sorry dense_compl_analytic
assert_no_sorry not_injective_iff_rowProjection
assert_no_sorry analytic_noninjective_mfderiv

end KAWA.CT
