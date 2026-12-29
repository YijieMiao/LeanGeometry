module

import SemiHessian
import Mathlib.Util.AssertNoSorry

/-!
# Nonlinear local estimate without an input Hölder bound on the gradient

For a squared cutoff, the scaled source is a smooth function of bounded
data and the first derivative multiplied by one power of the cutoff.
In particular this covers a variable quadratic polynomial in the gradient.
All real spatial Hessian components are estimated up to both time faces.
-/

section
noncomputable section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "Q(" t ")" => parabolicCylinder J(t) (univ : Set EU)
local notation "H(" u "," t "," x ")" => fderiv ℝ (fderiv ℝ (u t)) x
local notation "V(" χ "," u ")" => (fun t y ↦ (χ t y : ℝ)^2 • u t y)

assert_no_sorry LowerData
#print axioms LowerData
assert_no_sorry lowerData
#print axioms lowerData
assert_no_sorry fullResidual
#print axioms fullResidual
assert_no_sorry contDiff_fullResidual
#print axioms contDiff_fullResidual
assert_no_sorry fullResidual_bound
#print axioms fullResidual_bound
assert_no_sorry squared_system_hessian
#print axioms squared_system_hessian

example (P : Z × (EU →L[ℝ] F) → F) (hP : ContDiff ℝ 1 P)
    (B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (S : Set (ParabolicPoint EU)) (y : ParabolicPoint EU → Z)
      (a : ℝ → EU → M) (χ c : ℝ → EU → ℝ) (u : ℝ → EU → F),
      Controlled (1/2) B S (lowerData y a χ c u) →
      (∀ p ∈ S, DifferentiableAt ℝ (χ p.time) p.space ∧
        DifferentiableAt ℝ (u p.time) p.space) →
      (∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B) →
      (∀ p ∈ S, ‖u p.time p.space‖ ≤ B) →
      (∀ p ∈ S, ‖fderiv ℝ (u p.time) p.space‖ ≤ B) →
      LipschitzOnWith B (fun p ↦ χ p.time p.space) S →
      LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S →
      LipschitzOnWith B (fun p ↦ u p.time p.space) S →
      ∀ L : ℝ≥0, LipschitzOnWith L (fun p ↦ fderiv ℝ (V(χ,u) p.time) p.space) S →
        Controlled (1/2) (C*(1+NNReal.sqrt L)) S
          (fun p ↦ fullResidual P (lowerData y a χ c u p,
            χ p.time p.space • fderiv ℝ (u p.time) p.space)) :=
  fullResidual_bound P hP B

example (K : Set M) (hk : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (P : Z × (EU →L[ℝ] F) → F) (hP : ContDiff ℝ 1 P) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ B : ℝ≥0, ∃ H : ℝ≥0,
    ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
    ∀ A ∈ K, ∀ (a : ℝ → EU → M) (χ c : ℝ → EU → ℝ) (u f : ℝ → EU → F)
      (y : ParabolicPoint EU → Z),
      let S := cylinder x R T
      let v := V(χ,u)
      (∀ p ∈ S, (a p.time p.space).PosDef) →
      (∀ p ∈ S, ∀ i j, |a p.time p.space i j| ≤ B) →
      (∀ i j, Controlled (1/2) D S (fun p ↦ a p.time p.space i j - A i j)) →
      (∀ z ∈ Metric.closedBall x (R : ℝ), v 0 z = 0) →
      (∀ t ∈ J(T), tsupport (v t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU ↦ v p.time p.space) S →
      ContinuousOn (fun p : ℝ × EU ↦ (H(v,p.1,p.2),
        derivWithin (fun t ↦ v t p.2) J(T) p.1)) (J(T) ×ˢ Metric.closedBall x (R : ℝ)) →
      (∀ p ∈ S, ContDiffAt ℝ 2 (χ p.time) p.space ∧ ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t ↦ χ t p.space) (c p.time p.space) J(T) p.time ∧
        HasDerivWithinAt (fun t ↦ u t p.space)
          (matrixLap (a p.time p.space) H(u,p.time,p.space) + f p.time p.space) J(T) p.time) →
      (∀ p ∈ S, χ p.time p.space ^ 2 • f p.time p.space =
        P (y p,χ p.time p.space • fderiv ℝ (u p.time) p.space)) →
      Controlled (1/2) B S (lowerData y a χ c u) →
      (∀ p ∈ S, χ p.time p.space ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖fderiv ℝ (χ p.time) p.space‖ ≤ B) →
      (∀ p ∈ S, ‖u p.time p.space‖ ≤ B) →
      (∀ p ∈ S, ‖fderiv ℝ (u p.time) p.space‖ ≤ B) →
      LipschitzOnWith B (fun p ↦ χ p.time p.space) S →
      LipschitzOnWith B (fun p ↦ fderiv ℝ (χ p.time) p.space) S →
      LipschitzOnWith B (fun p ↦ u p.time p.space) S →
      LipschitzOnWith H (fun p ↦ fderiv ℝ (v p.time) p.space) Q(T) ∧
      Controlled (1/2) H S (fun p ↦ H(v,p.time,p.space)) :=
  squared_system_hessian K hk hK P hP

end KAWA.Cutoff
