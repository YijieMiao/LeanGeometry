module

import Suffix
import Mathlib.Util.AssertNoSorry

/-! # Rebase all fields of a vector evolution equation at a later initial time -/

noncomputable section
namespace KAWA.OpenDomain.SuffixTests

open Set KAWA.Cutoff
open scoped NNReal
open DifferentialGeometry.Analysis.Schauder

assert_no_sorry KAWA.OpenDomain.suffix_mapsTo
#print axioms KAWA.OpenDomain.suffix_mapsTo
assert_no_sorry KAWA.OpenDomain.suffix_smooth
#print axioms KAWA.OpenDomain.suffix_smooth
assert_no_sorry KAWA.OpenDomain.suffix_hasDerivWithinAt
#print axioms KAWA.OpenDomain.suffix_hasDerivWithinAt
assert_no_sorry KAWA.OpenDomain.suffix_cylinder_mapsTo
#print axioms KAWA.OpenDomain.suffix_cylinder_mapsTo
assert_no_sorry KAWA.OpenDomain.suffix_lipschitz
#print axioms KAWA.OpenDomain.suffix_lipschitz

variable {a b : ℝ≥0} (hab : a < b) {V W : Type*} [NormedAddCommGroup V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "I" => Set.Icc (0 : ℝ) (b : ℝ)
local notation "J" => Set.Icc (0 : ℝ) ((b - a : ℝ≥0) : ℝ)

include hab

example : MapsTo (fun r : ℝ ↦ (a : ℝ) + r) J I := suffix_mapsTo hab

example [NormedSpace ℝ V] {Ω : Set V} {v : ℝ → V → W} (hv : LocallySmoothOnProduct I Ω v) :
    LocallySmoothOnProduct J Ω (fun r y ↦ v ((a : ℝ) + r) y) :=
  suffix_smooth hab hv

example {v : ℝ → W} {w : W} {r : ℝ} (h : HasDerivWithinAt v w I ((a : ℝ) + r)) :
    HasDerivWithinAt (fun z ↦ v ((a : ℝ) + z)) w J r :=
  suffix_hasDerivWithinAt hab h

variable {o : V} {ρ C : ℝ≥0}

example : MapsTo (fun p : ParabolicPoint V ↦ parabolicPoint ((a : ℝ) + p.time) p.space)
    (cylinder o ρ (b - a)) {p ∈ cylinder o ρ b | (a : ℝ) ≤ p.time} :=
  suffix_cylinder_mapsTo hab

example {M : Type*} [MetricSpace M] {f : ParabolicPoint V → M}
    (h : LipschitzOnWith C f {p ∈ cylinder o ρ b | (a : ℝ) ≤ p.time}) :
    LipschitzOnWith C (fun p ↦ f (parabolicPoint ((a : ℝ) + p.time) p.space))
      (cylinder o ρ (b - a)) :=
  suffix_lipschitz hab h

example [NormedSpace ℝ V] {Ω : Set V} {v rhs : ℝ → V → W}
    (hv : LocallySmoothOnProduct I Ω v)
    (heq : ∀ r ∈ I, ∀ y ∈ Ω, HasDerivWithinAt (fun t ↦ v t y) (rhs r y) I r)
    (hl : LipschitzOnWith C (fun p : ParabolicPoint V ↦ v p.time p.space)
      {p ∈ cylinder o ρ b | (a : ℝ) ≤ p.time}) :
    let u := fun t y ↦ v ((a : ℝ) + t) y
    LocallySmoothOnProduct J Ω u ∧
    (∀ r ∈ J, ∀ y ∈ Ω, HasDerivWithinAt (fun t ↦ u t y) (rhs ((a : ℝ) + r) y) J r) ∧
    LipschitzOnWith C (fun p : ParabolicPoint V ↦ u p.time p.space) (cylinder o ρ (b - a)) := by
  refine ⟨suffix_smooth hab hv,?_,suffix_lipschitz hab hl⟩
  intro r hr y hy
  exact suffix_hasDerivWithinAt hab (heq _ (suffix_mapsTo hab hr) y hy)

end KAWA.OpenDomain.SuffixTests
