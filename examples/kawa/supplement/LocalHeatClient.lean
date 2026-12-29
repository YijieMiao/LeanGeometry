module

public import LocalHeat
import Mathlib.Util.AssertNoSorry

/-!
# Local parabolic equation in original coordinates

The independent call fixes the radius and the estimate before selecting
the source. It also verifies the within-time equation on both faces.
-/

namespace KAWA.LocalHeatClient
open KAWA.LocalHeat KAWA.Perturbed Set
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {β H B R : ℝ≥0} (x : EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (hA : (A 0 x).PosDef)
    (hb : 0 < β) (hb' : β < 1) (hR : 0 < R)
local notation "X" => EuclideanSpace ℝ ι
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) ((R : ℝ)^2)) (Metric.closedBall x (R : ℝ))

include hA hb hb' hR

example (hle : R ≤ 1)
    (h : ∀ i j, HolderWith H β ((Q).domRestrict fun p => A p.time p.space i j))
    (hk : perturbationFactor (A 0 x) hA β (H * R ^ (β : ℝ)) 1 < 1)
    (F : ℝ → X → E)
    (hs : ∀ p ∈ Q, ‖F p.time p.space‖ ≤ B)
    (hf : HolderWith B β ((Q).domRestrict fun p => F p.time p.space)) :
    ∃ v : ℝ → X → E, v 0 = 0 ∧ IsParabolicC2On Q v ∧
      (∀ t ∈ Icc 0 ((R : ℝ)^2), ∀ y ∈ Metric.closedBall x (R : ℝ),
        HasDerivAt (fun s => v s y)
          (matrixLap (A t y) (fderiv ℝ (fderiv ℝ (v t)) y) + F t y) t) ∧
      eParabolicC2HolderGaugeOn β Q v ≤ parabolicC2HolderRescaleConst R⁻¹ β
        (B * R^2 / (1 - perturbationFactor (A 0 x) hA β (H * R ^ (β : ℝ)) 1) *
          spdHeatPotentialSchauderConst (A 0 x) hA β 1 1 1) :=
  exists_local_heat_closed x A hA F hb hb' hR hle h hk hs hf

example (h : ∀ i j, HolderWith H β ((Q).domRestrict fun p => A p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ L : ℝ≥0, ∀ (K : ℝ≥0) (F : ℝ → X → E),
      (∀ p ∈ parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2)) (Metric.closedBall x (s : ℝ)),
        ‖F p.time p.space‖ ≤ K) →
      HolderWith K β ((parabolicCylinder (Icc (0 : ℝ) ((s : ℝ)^2))
        (Metric.closedBall x (s : ℝ))).domRestrict fun p => F p.time p.space) →
      ∃ v : ℝ → X → E, v 0 = 0 ∧
        IsParabolicC2On (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x (s : ℝ))) v ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ y ∈ Metric.closedBall x (s : ℝ),
          HasDerivAt (fun z => v z y)
            (matrixLap (A t y) (fderiv ℝ (fderiv ℝ (v t)) y) + F t y) t) ∧
        eParabolicC2HolderGaugeOn β (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x (s : ℝ))) v ≤ ↑(L*K) :=
  exists_local_heat_radius x A hA hb hb' hR h

/-- A single local choice that works for every bounded Hölder forcing
on the original cylinder, including a nonzero initial trace. -/
public theorem local_coordinate_solution
    (h : ∀ i j, HolderWith H β ((Q).domRestrict fun p => A p.time p.space i j)) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ R ∧ ∃ L : ℝ≥0, ∀ (K : ℝ≥0) (F : ℝ → X → E),
      (∀ p ∈ Q, ‖F p.time p.space‖ ≤ K) →
      HolderWith K β ((Q).domRestrict fun p => F p.time p.space) →
      ∃ v : ℝ → X → E, v 0 = 0 ∧
        (∀ y ∈ Metric.closedBall x (s : ℝ),
          derivWithin (fun z => v z y) (Icc 0 ((s : ℝ)^2)) 0 = F 0 y) ∧
        (∀ t ∈ Icc 0 ((s : ℝ)^2), ∀ y ∈ Metric.closedBall x (s : ℝ),
          derivWithin (fun z => v z y) (Icc 0 ((s : ℝ)^2)) t -
            (∑ i : ι, ∑ j : ι, A t y i j •
              fderiv ℝ (fderiv ℝ (v t)) y (EuclideanSpace.basisFun ι ℝ i)
                (EuclideanSpace.basisFun ι ℝ j)) = F t y) ∧
        eParabolicC2HolderGaugeOn β (parabolicCylinder (Icc 0 ((s : ℝ)^2))
          (Metric.closedBall x (s : ℝ))) v ≤ ↑(L*K) := by
  obtain ⟨s, hs, hsR, L, solve⟩ := exists_local_heat_radius (F := E) x A hA hb hb' hR h
  refine ⟨s, hs, hsR, L, ?_⟩
  intro K F hm hf
  have sub : parabolicCylinder (Icc 0 ((s : ℝ)^2)) (Metric.closedBall x (s : ℝ)) ⊆ Q := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans (by gcongr)⟩,
      Metric.closedBall_subset_closedBall (by exact_mod_cast hsR) hp.2⟩
  obtain ⟨v, h0, _, hpde, he⟩ :=
    solve K F (fun p hp => hm p (sub hp)) ((HolderWith.restrict_iff.mp hf).mono sub).holderWith
  have ht : 0 < (s : ℝ)^2 := by positivity
  refine ⟨v, h0, ?_, ?_, he⟩
  · intro y hy
    have hi : (0 : ℝ) ∈ Icc 0 ((s : ℝ)^2) := ⟨le_rfl, ht.le⟩
    rw [(hpde 0 hi y hy).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt hi), h0]
    simp [matrixLap]
  · intro t h' y hy
    rw [(hpde t h' y hy).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt h')]
    exact add_sub_cancel_left _ _

end KAWA.LocalHeatClient

assert_no_sorry KAWA.LocalHeat.exists_local_heat_closed
#print axioms KAWA.LocalHeat.exists_local_heat_closed
assert_no_sorry KAWA.LocalHeat.exists_local_heat_radius
#print axioms KAWA.LocalHeat.exists_local_heat_radius
assert_no_sorry KAWA.LocalHeatClient.local_coordinate_solution
#print axioms KAWA.LocalHeatClient.local_coordinate_solution
