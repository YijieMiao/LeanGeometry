module
import AbsorbGradient
import Mathlib.Util.AssertNoSorry

namespace KAWA.Cutoff
open Set Filter Matrix
open scoped NNReal ENNReal Topology
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "EU" => EuclideanSpace ℝ n
local notation "M" => Matrix n n ℝ
local notation "J(" t ")" => Icc (0 : ℝ) (t : ℝ)
local notation "Q(" t ")" => parabolicCylinder J(t) (univ : Set EU)
local notation "H(" u "," t "," x ")" => fderiv ℝ (fderiv ℝ (u t)) x

assert_no_sorry uniform_sublinear_hessian
#print axioms uniform_sublinear_hessian
assert_no_sorry compact_sublinear_hessian
#print axioms compact_sublinear_hessian

example (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) (B C : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∃ H : ℝ≥0, ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ p ∈ cylinder x R T, ∀ i j, |a p.time p.space i j| ≤ B) →
      (∀ i j, Controlled (1/2) D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ J(T), tsupport (u t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (cylinder x R T) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      ContinuousOn (fun p : ℝ × EU ↦
        (H(u,p.1,p.2), matrixLap (a p.1 p.2) H(u,p.1,p.2) + f p.1 p.2))
        (J(T) ×ˢ Metric.closedBall x (R : ℝ)) →
      (∀ L : ℝ≥0, LipschitzOnWith L (fun p ↦ fderiv ℝ (u p.time) p.space) (cylinder x R T) →
        Controlled (1/2) (C*(1 + NNReal.sqrt L)) (cylinder x R T) (fun p ↦ f p.time p.space)) →
      LipschitzOnWith H (fun p ↦ fderiv ℝ (u p.time) p.space) Q(T) ∧
      Controlled (1/2) H (cylinder x R T) (fun p ↦ H(u,p.time,p.space)) :=
  compact_sublinear_hessian K hc hK B C

example (K : Set M) (hc : IsCompact K)
    (hK : ∀ A ∈ K, A.PosDef) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ B C : ℝ≥0, ∃ H : ℝ≥0, ∀ (x : EU) (R T : ℝ≥0), 0 < T → T ≤ 1 →
      ∀ A ∈ K, ∀ a : ℝ → EU → M,
      (∀ p ∈ cylinder x R T, (a p.time p.space).PosDef) →
      (∀ p ∈ cylinder x R T, ∀ i j, |a p.time p.space i j| ≤ B) →
      (∀ i j, Controlled (1/2) D (cylinder x R T) (fun p => a p.time p.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ u f : ℝ → EU → F,
      (∀ y ∈ Metric.closedBall x (R : ℝ), u 0 y = 0) →
      (∀ t ∈ J(T), tsupport (u t) ⊆ Metric.ball x (R : ℝ)) →
      ContinuousOn (fun p : ParabolicPoint EU => u p.time p.space) (cylinder x R T) →
      (∀ p ∈ cylinder x R T, ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space)
          (matrixLap (a p.time p.space) (fderiv ℝ (fderiv ℝ (u p.time)) p.space) +
            f p.time p.space) (Icc 0 T) p.time) →
      ContinuousOn (fun p : ℝ × EU ↦
        (H(u,p.1,p.2), matrixLap (a p.1 p.2) H(u,p.1,p.2) + f p.1 p.2))
        (J(T) ×ˢ Metric.closedBall x (R : ℝ)) →
      (∀ L : ℝ≥0, LipschitzOnWith L (fun p ↦ fderiv ℝ (u p.time) p.space) (cylinder x R T) →
        Controlled (1/2) (C*(1 + NNReal.sqrt L)) (cylinder x R T) (fun p ↦ f p.time p.space)) →
      LipschitzOnWith H (fun p ↦ fderiv ℝ (u p.time) p.space) Q(T) ∧
      Controlled (1/2) H (cylinder x R T) (fun p ↦ H(u,p.time,p.space)) :=
  uniform_sublinear_hessian K hc hK

end KAWA.Cutoff
