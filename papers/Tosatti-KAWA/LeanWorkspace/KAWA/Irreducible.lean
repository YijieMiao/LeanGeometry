module

public import LeanWorkspace.KAWA.AnalyticSet

/-! # KAWA §2.4, irreducibility of an analytic subvariety -/

public section
namespace KAWA
open scoped Manifold ContDiff

/-- The two-piece criterion on p. 8, TeX line 248, with no separate nonemptiness clause. -/
@[expose] def IsIrreducibleAnalyticSubvariety (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    (V : Set X) : Prop :=
  IsAnalyticSubvariety E V ∧
    ¬ ∃ V₁ V₂ : Set X, IsAnalyticSubvariety E V₁ ∧ IsAnalyticSubvariety E V₂ ∧
      V₁ ≠ V ∧ V₂ ≠ V ∧ V = V₁ ∪ V₂

end KAWA
