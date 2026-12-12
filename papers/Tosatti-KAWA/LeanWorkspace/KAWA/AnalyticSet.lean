module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # KAWA §2.4, analytic subvarieties of a compact complex manifold

The atlas is complex analytic, with a finite-dimensional complex model and no boundary.
For the local equations, holomorphic means complex differentiable on the open domain.
Only the restrictions to that domain enter the definition.
-/

public section
namespace KAWA
open scoped Manifold ContDiff

/-- The common zero locus description on p. 8 of the lecture notes, TeX lines 241–244.
The neighbourhood, number of equations and their functions may all depend on the point. -/
@[expose] def IsAnalyticSubvariety (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] (V : Set X) : Prop :=
  IsClosed V ∧ ∀ x ∈ V, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ N : ℕ, 0 < N ∧ ∃ f : Fin N → X → ℂ,
      (∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f i) U) ∧
      V ∩ U = {y ∈ U | ∀ i, f i y = 0}

end KAWA
