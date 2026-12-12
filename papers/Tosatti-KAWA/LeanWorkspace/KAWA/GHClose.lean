module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact

/-! # KAWA §2.6, p. 10, formulas (2.5)–(2.8) -/

public section
namespace KAWA

/-- The two maps in the notes are arbitrary functions, with a common error budget. -/
@[expose] def GHClose (X : Type*) (Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (ε : Set.Ioi (0 : ℝ)) : Prop :=
  ∃ (F : X → Y) (G : Y → X),
    (∀ x₁ x₂, |dist x₁ x₂ - dist (F x₁) (F x₂)| ≤ ε.val) ∧
    (∀ y₁ y₂, |dist y₁ y₂ - dist (G y₁) (G y₂)| ≤ ε.val) ∧
    (∀ x, dist x (G (F x)) ≤ ε.val) ∧
    (∀ y, dist y (F (G y)) ≤ ε.val)

end KAWA
