module

public import PerturbedHeat
import Mathlib.Util.AssertNoSorry

/-!
# Independent client of the variable principal coefficient estimate

The input is the actual coefficient field, without a prescribed additive
decomposition. We use the perturbative inverse by subtracting the frozen
matrix and then expand its contraction in coordinates.
-/

namespace KAWA.PerturbedClient
open Set KAWA.Perturbed
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal ENNReal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α ε M : ℝ≥0} {S : ℝ}
local notation "X" => EuclideanSpace ℝ ι
local notation "U" => parabolicCylinder (Icc (0 : ℝ) S) (univ : Set X)

example (A : Matrix ι ι ℝ) (hA : A.PosDef) (ha : 0 < α) (ha' : α < 1) (ht : 0 < S)
    (d : ℝ → X → Matrix ι ι ℝ)
    (hd : ∀ t ∈ Icc 0 S, ∀ y i j, ‖d t y i j‖ ≤ ε)
    (hh : ∀ i j, HolderWith ε α
      ((U).domRestrict fun p => d p.time p.space i j))
    (hk : perturbationFactor A hA α ε S < 1)
    (g : ℝ → X → E)
    (hm : ∀ t ∈ Icc 0 S, ∀ y, ‖g t y‖ ≤ M)
    (hg : HolderWith M α ((U).domRestrict fun p => g p.time p.space)) :
    ∃ v : ℝ → X → E, v 0 = 0 ∧
      (∀ y, fderiv ℝ (fderiv ℝ (v 0)) y = 0 ∧
        HasDerivWithinAt (fun t => v t y) (g 0 y) (Icc 0 S) 0) ∧
      IsParabolicC2On U v ∧
      (∀ t ∈ Icc 0 S, ∀ y, HasDerivAt (fun r => v r y)
        (matrixLap (A + d t y) (fderiv ℝ (fderiv ℝ (v t)) y) + g t y) t) ∧
      eParabolicC2HolderGaugeOn α U v ≤
        ↑(M / (1 - perturbationFactor A hA α ε S) *
          spdHeatPotentialSchauderConst A hA α 1 1 S) :=
  exists_perturbed_heat_closed A hA ha ha' ht d hd hh hk g hm hg

/-- The nondivergence equation with the given coefficient matrix field,
written using within-slab derivatives and the Euclidean basis. -/
public theorem variable_coordinate_equation
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (ha : 0 < α) (ha' : α < 1) (ht : 0 < S)
    (a : ℝ → X → Matrix ι ι ℝ)
    (hd : ∀ t ∈ Icc 0 S, ∀ y i j, ‖a t y i j - A i j‖ ≤ ε)
    (hh : ∀ i j, HolderWith ε α
      ((U).domRestrict fun p => a p.time p.space i j))
    (hk : 2 * (Fintype.card ι : ℝ≥0)^2 * ε *
      spdHeatPotentialSchauderConst A hA α 1 1 S < 1)
    (g : ℝ → X → E)
    (hm : ∀ t ∈ Icc 0 S, ∀ y, ‖g t y‖ ≤ M)
    (hg : HolderWith M α ((U).domRestrict fun p => g p.time p.space)) :
    ∃ v : ℝ → X → E, v 0 = 0 ∧
      IsParabolicC2On U v ∧
      (∀ y, derivWithin (fun r => v r y) (Icc 0 S) 0 = g 0 y) ∧
      (∀ t ∈ Icc 0 S, ∀ y, derivWithin (fun r => v r y) (Icc 0 S) t -
        (∑ i : ι, ∑ j : ι, a t y i j •
          fderiv ℝ (fderiv ℝ (v t)) y (EuclideanSpace.basisFun ι ℝ i)
            (EuclideanSpace.basisFun ι ℝ j)) = g t y) ∧
      eParabolicC2HolderGaugeOn α U v ≤
        ↑(M / (1 - perturbationFactor A hA α ε S) *
          spdHeatPotentialSchauderConst A hA α 1 1 S) := by
  let b := fun t y => a t y - A
  have hbh : ∀ i j, HolderWith ε α ((U).domRestrict fun p => b p.time p.space i j) := by
    intro i j p q
    simpa only [domRestrict_apply, b, Matrix.sub_apply, edist_sub_right] using hh i j p q
  obtain ⟨v, h0, hi, hr, hpde, he⟩ :=
    exists_perturbed_heat_closed A hA ha ha' ht b hd hbh hk g hm hg
  refine ⟨v, h0, hr, ?_, ?_, he⟩
  · exact fun y => (hi y).2.derivWithin
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt ⟨le_rfl, ht.le⟩)
  · intro t h y
    rw [(hpde t h y).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt h)]
    rw [show A + b t y = a t y by simp [b]]
    exact add_sub_cancel_left _ _

end KAWA.PerturbedClient

assert_no_sorry KAWA.Perturbed.perturbationFactor
#print axioms KAWA.Perturbed.perturbationFactor
assert_no_sorry KAWA.Perturbed.exists_perturbed_heat_closed
#print axioms KAWA.Perturbed.exists_perturbed_heat_closed
assert_no_sorry KAWA.PerturbedClient.variable_coordinate_equation
#print axioms KAWA.PerturbedClient.variable_coordinate_equation
