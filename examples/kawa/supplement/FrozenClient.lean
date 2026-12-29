module

public import FrozenEndpoint
import Mathlib.Util.AssertNoSorry

/-!
# Public client for the frozen Euclidean heat equation

This client checks the two endpoint derivatives of the Duhamel solution,
the full closed-slab existence type, and the equation in coordinates with
a within-time derivative. The latter needs no coefficient contraction API.
-/

open KAWA.Frozen
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open Set
open scoped NNReal

namespace KAWA.FrozenClient

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α C M : ℝ≥0} {T : ℝ} (hα : 0 < α) (hα' : α < 1) (ht : 0 < T)
    (a : Matrix ι ι ℝ) (ha : a.PosDef)
    (g : ℝ → BoundedContinuousFunction (EuclideanSpace ℝ ι) E)
    (hm : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ M)
    (hc : HolderWith C α
      ((parabolicCylinder (Icc 0 T) univ).domRestrict fun z => g z.time z.space))

local notation "X" => EuclideanSpace ℝ ι

include hα hα' hm hc

include ht in
example (x : X) :
    HasDerivWithinAt (fun s => spdHeatDuhamel a ha s g x) (g 0 x) (Ici 0) 0 :=
  spdHeatDuhamel_right_derivative hα hα' ht a ha g hm hc x

example {L : ℝ} (hL : 0 < L) (hlt : L < T) :
    frozenSolution a ha g 0 = 0 ∧
    spdHeatDuhamelGradient a ha 0 g = 0 ∧ spdHeatDuhamelHessian a ha 0 g = 0 ∧
    (∀ t ∈ Icc 0 L, ∀ y,
      HasFDerivAt (frozenSolution a ha g t) (spdHeatDuhamelGradient a ha t g y) y ∧
      HasFDerivAt (spdHeatDuhamelGradient a ha t g) (spdHeatDuhamelHessian a ha t g y) y ∧
      HasDerivAt (fun r => frozenSolution a ha g r y)
        (matrixLap a (spdHeatDuhamelHessian a ha t g y) + g t y) t ∧
      HasDerivWithinAt (fun r => spdHeatDuhamel a ha r g y)
        (matrixLap a (spdHeatDuhamelHessian a ha t g y) + g t y) (Icc 0 L) t) ∧
    IsParabolicC2On (parabolicCylinder (Icc 0 L) univ) (frozenSolution a ha g) ∧
    eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 L) univ)
      (frozenSolution a ha g) ≤ spdHeatPotentialSchauderConst a ha α C M L :=
  frozenSolution_closed hα hα' a ha g hm hc hL hlt

include ht in
example :
    ∃ v : ℝ → X → E,
      v 0 = 0 ∧
      (∀ y, fderiv ℝ (fderiv ℝ (v 0)) y = 0 ∧
        HasDerivWithinAt (fun t => v t y) (g 0 y) (Icc 0 T) 0) ∧
      IsParabolicC2On (parabolicCylinder (Icc 0 T) univ) v ∧
      (∀ t ∈ Icc 0 T, ∀ y, HasDerivAt (fun r => v r y)
        (matrixLap a (fderiv ℝ (fderiv ℝ (v t)) y) + g t y) t) ∧
      eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 T) univ) v ≤
        spdHeatPotentialSchauderConst a ha α C M T :=
  exists_spdHeat_closed hα hα' ht a ha g hm hc

include ht in
/-- An actual call stated entirely with within-time derivatives, including
the top face. Expand the operator as a sum in the Euclidean basis. -/
public theorem closed_coordinate_equation :
    ∃ u : ℝ → X → E,
      u 0 = 0 ∧
      IsParabolicC2On (parabolicCylinder (Icc 0 T) univ) u ∧
      (∀ y, derivWithin (fun r => u r y) (Icc 0 T) 0 = g 0 y) ∧
      (∀ t ∈ Icc 0 T, ∀ y, derivWithin (fun r => u r y) (Icc 0 T) t -
        (∑ i : ι, ∑ j : ι, a i j •
          fderiv ℝ (fderiv ℝ (u t)) y (EuclideanSpace.basisFun ι ℝ i)
            (EuclideanSpace.basisFun ι ℝ j)) = g t y) ∧
      eParabolicC2HolderGaugeOn α (parabolicCylinder (Icc 0 T) univ) u ≤
        spdHeatPotentialSchauderConst a ha α C M T := by
  obtain ⟨u, h0, hi, hr, hp, he⟩ := exists_spdHeat_closed hα hα' ht a ha g hm hc
  refine ⟨u, h0, hr, ?_, ?_, he⟩
  · exact fun y => (hi y).2.derivWithin
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt ⟨le_rfl, ht.le⟩)
  · intro t h y
    rw [(hp t h y).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt h)]
    exact add_sub_cancel_left _ _

end KAWA.FrozenClient

assert_no_sorry KAWA.Frozen.spdHeatDuhamel_right_derivative
#print axioms KAWA.Frozen.spdHeatDuhamel_right_derivative
assert_no_sorry KAWA.Frozen.frozenSolution
#print axioms KAWA.Frozen.frozenSolution
assert_no_sorry KAWA.Frozen.frozenSolution_eq
#print axioms KAWA.Frozen.frozenSolution_eq
assert_no_sorry KAWA.Frozen.frozenSolution_schauder
#print axioms KAWA.Frozen.frozenSolution_schauder
assert_no_sorry KAWA.Frozen.frozenSolution_closed
#print axioms KAWA.Frozen.frozenSolution_closed
assert_no_sorry KAWA.Frozen.exists_spdHeat_closed
#print axioms KAWA.Frozen.exists_spdHeat_closed
assert_no_sorry KAWA.FrozenClient.closed_coordinate_equation
#print axioms KAWA.FrozenClient.closed_coordinate_equation
