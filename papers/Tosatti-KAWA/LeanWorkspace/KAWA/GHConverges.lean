module

public import LeanWorkspace.KAWA.GHClose
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # KAWA §2.6, convergence of a family of compact metric spaces -/

public section
namespace KAWA
open scoped NNReal

/-- Times, including the threshold, range over the closed nonnegative half-line. -/
@[expose] def GHConverges (X : ℝ≥0 → Type*) (Y : Type*) [∀ t, MetricSpace (X t)]
    [MetricSpace Y] [∀ t, CompactSpace (X t)] [CompactSpace Y] : Prop :=
  ∀ ε : Set.Ioi (0 : ℝ), ∃ T : ℝ≥0, ∀ t ≥ T, GHClose (X t) Y ε

end KAWA
