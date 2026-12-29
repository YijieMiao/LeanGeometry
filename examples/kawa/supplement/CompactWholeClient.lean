module

public import CompactWholeBall
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Util.AssertNoSorry

/-!
# Uniform whole-space Hessian clients

The final call checks the whole-space estimate for a compactly supported
solution with a complex matrix target. Both constants are selected before
the matrix size.
-/

namespace KAWA.CompactWholeClient
open Set Filter KAWA.Cutoff KAWA.Perturbed
open scoped NNReal Topology
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Cutoff.vector_whole_hessian
#print axioms KAWA.Cutoff.vector_whole_hessian
assert_no_sorry KAWA.Cutoff.compact_whole_hessian
#print axioms KAWA.Cutoff.compact_whole_hessian
assert_no_sorry KAWA.Cutoff.compact_ball_hessian_extension
#print axioms KAWA.Cutoff.compact_ball_hessian_extension
assert_no_sorry KAWA.Cutoff.compact_whole_ball_hessian
#print axioms KAWA.Cutoff.compact_whole_ball_hessian
assert_no_sorry KAWA.Cutoff.compact_open_ball_hessian
#print axioms KAWA.Cutoff.compact_open_ball_hessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {β C D : ℝ≥0} {s N : ℝ}
local notation "V" => EuclideanSpace ℝ ι
local notation "Aₘ" => Matrix ι ι ℝ
local notation "P(" b ")" => parabolicCylinder (Icc (0 : ℝ) b) (univ : Set V)

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hβ : 0 < β) (hβ' : β < 1) (hs : 0 < s) (hs' : s ≤ 1)
    (A : Aₘ) (ha : A.PosDef) (a : ℝ → V → Aₘ)
    (hp : ∀ t ∈ Icc 0 s, ∀ y, (a t y).PosDef)
    (hd : ∀ i j, Controlled β D P(s) (fun q => a q.time q.space i j - A i j))
    (hk : perturbationFactor A ha β D 1 < 1)
    (v g : ℝ → V → F) (hz : v 0 = 0)
    (hb : ∀ t ∈ Icc 0 s, ∀ y, ‖v t y‖ ≤ N)
    (hc : ContinuousOn (fun q : ParabolicPoint V => v q.time q.space) P(s))
    (hr : ∀ t ∈ Icc 0 s, ∀ y, ContDiffAt ℝ 2 (v t) y)
    (hv : ∀ t ∈ Icc 0 s, ∀ y, HasDerivWithinAt (fun r => v r y)
      (matrixLap (a t y) (fderiv ℝ (fderiv ℝ (v t)) y) + g t y) (Icc 0 s) t)
    (hg : Controlled β C P(s) (fun q => g q.time q.space)) :
    Controlled β (C / (1 - perturbationFactor A ha β D 1) *
      spdHeatPotentialSchauderConst A ha β 1 1 1) P(s)
      (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  vector_whole_hessian hβ hβ' hs hs' A ha a hp hd hk v g hz hb hc hr hv hg

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d : ℝ≥0, 0 < d ∧ ∃ J : ℝ≥0, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ A ∈ S,
      ∀ a : ℝ → V → Aₘ,
      (∀ t ∈ Icc 0 b, ∀ y, (a t y).PosDef) →
      (∀ i j, Controlled β d P(b) (fun q => a q.time q.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ M : ℝ, ∀ v g : ℝ → V → F, v 0 = 0 →
      (∀ t ∈ Icc 0 b, ∀ y, ‖v t y‖ ≤ M) →
      ContinuousOn (fun q : ParabolicPoint V => v q.time q.space) P(b) →
      (∀ t ∈ Icc 0 b, ∀ y, ContDiffAt ℝ 2 (v t) y) →
      (∀ t ∈ Icc 0 b, ∀ y, HasDerivWithinAt (fun r => v r y)
        (matrixLap (a t y) (fderiv ℝ (fderiv ℝ (v t)) y) + g t y) (Icc 0 b) t) →
      Controlled β c P(b) (fun q => g q.time q.space) →
      Controlled β (J*c) P(b) (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  compact_whole_hessian S hc hp hβ hβ'

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d : ℝ≥0, 0 < d ∧ ∃ J : ℝ≥0, ∀ (o : V) (b τ : ℝ≥0), 0 < τ → τ ≤ 1 →
      ∀ A ∈ S, ∀ a : ℝ → V → Aₘ,
      (∀ q ∈ cylinder o b τ, (a q.time q.space).PosDef) →
      (∀ i j, Controlled β d (cylinder o b τ) (fun q => a q.time q.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ w g : ℝ → V → F,
      (∀ y ∈ Metric.closedBall o (b : ℝ), w 0 y = 0) →
      (∀ t ∈ Icc 0 (τ : ℝ), ∀ z ∈ Metric.sphere o (b : ℝ), w t =ᶠ[𝓝 z] 0) →
      ContinuousOn (fun q : ParabolicPoint V => w q.time q.space) (cylinder o b τ) →
      (∀ q ∈ cylinder o b τ, ContDiffAt ℝ 2 (w q.time) q.space ∧
        HasDerivWithinAt (fun t => w t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (w q.time)) q.space) +
            g q.time q.space) (Icc 0 τ) q.time) →
      Controlled β c (cylinder o b τ) (fun q => g q.time q.space) →
      ∃ v : ℝ → V → F, v 0 = 0 ∧
        (∀ t ∈ Icc 0 (τ : ℝ), tsupport (v t) ⊆ Metric.ball o (b : ℝ) ∧
          ∀ y ∈ Metric.closedBall o (b : ℝ), v t =ᶠ[𝓝 y] w t) ∧
        Controlled β (J*c) P(τ) (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  compact_ball_hessian_extension S hc hp hβ hβ'

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d : ℝ≥0, 0 < d ∧ ∃ J : ℝ≥0, ∀ (o : V) (b τ : ℝ≥0), 0 < τ → τ ≤ 1 →
      ∀ A ∈ S, ∀ a : ℝ → V → Aₘ,
      (∀ q ∈ cylinder o b τ, (a q.time q.space).PosDef) →
      (∀ i j, Controlled β d (cylinder o b τ) (fun q => a q.time q.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ w g : ℝ → V → F,
      (∀ y ∈ Metric.closedBall o (b : ℝ), w 0 y = 0) →
      (∀ t ∈ Icc 0 (τ : ℝ), tsupport (w t) ⊆ Metric.ball o (b : ℝ)) →
      ContinuousOn (fun q : ParabolicPoint V => w q.time q.space) (cylinder o b τ) →
      (∀ q ∈ cylinder o b τ, ContDiffAt ℝ 2 (w q.time) q.space ∧
        HasDerivWithinAt (fun t => w t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (w q.time)) q.space) +
            g q.time q.space) (Icc 0 τ) q.time) →
      Controlled β c (cylinder o b τ) (fun q => g q.time q.space) →
      Controlled β (J*c) P(τ) (fun q => fderiv ℝ (fderiv ℝ (w q.time)) q.space) :=
  compact_whole_ball_hessian S hc hp hβ hβ'

local notation "U(" o "," b "," τ ")" =>
  parabolicCylinder (Icc (0 : ℝ) τ) (Metric.ball o (b : ℝ))

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d : ℝ≥0, 0 < d ∧ ∃ J : ℝ≥0, ∀ (o : V) (b r τ : ℝ≥0), r < b → 0 < τ → τ ≤ 1 →
      ∀ A ∈ S, ∀ a : ℝ → V → Aₘ,
      (∀ q ∈ U(o,b,τ), (a q.time q.space).PosDef) →
      (∀ i j, Controlled β d (U(o,b,τ)) (fun q => a q.time q.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ w g : ℝ → V → F,
      (∀ y ∈ Metric.ball o (b : ℝ), w 0 y = 0) →
      (∀ t ∈ Icc 0 (τ : ℝ), ∀ y ∈ Metric.ball o (b : ℝ),
        y ∉ Metric.closedBall o (r : ℝ) → w t y = 0) →
      ContinuousOn (fun q : ParabolicPoint V => w q.time q.space) (U(o,b,τ)) →
      (∀ q ∈ U(o,b,τ), ContDiffAt ℝ 2 (w q.time) q.space ∧
        HasDerivWithinAt (fun t => w t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (w q.time)) q.space) +
            g q.time q.space) (Icc 0 τ) q.time) →
      Controlled β c (U(o,b,τ)) (fun q => g q.time q.space) →
      ∃ v : ℝ → V → F, v 0 = 0 ∧
        (∀ t ∈ Icc 0 (τ : ℝ), tsupport (v t) ⊆ Metric.ball o (b : ℝ) ∧
          ∀ y ∈ Metric.ball o (b : ℝ), v t =ᶠ[𝓝 y] w t) ∧
        Controlled β (J*c) P(τ) (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  compact_open_ball_hessian S hc hp hβ hβ'

omit [DecidableEq ι] [Nonempty ι] in
private theorem direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (ParabolicPoint V)} {v : ℝ → V → F}
    (h : Controlled β C S (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space)) :
    ∀ q ∈ S, ∀ y z : V,
      ‖fderiv ℝ (fderiv ℝ (v q.time)) q.space y z‖ ≤ C * ‖y‖ * ‖z‖ := by
  intro q hq y z
  let D := fderiv ℝ (fderiv ℝ (v q.time)) q.space
  exact ((D y).le_opNorm z).trans (mul_le_mul_of_nonneg_right
    ((D.le_opNorm y).trans (mul_le_mul_of_nonneg_right (h.1 q hq) (norm_nonneg _))) (norm_nonneg _))

open scoped Matrix.Norms.Elementwise

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d : ℝ≥0, 0 < d ∧ ∃ J : ℝ≥0, ∀ (o : V) (b τ : ℝ≥0), 0 < τ → τ ≤ 1 →
      ∀ a : ℝ → V → Aₘ, a 0 o ∈ S →
      (∀ q ∈ cylinder o b τ, (a q.time q.space).PosDef) →
      (∀ i j, Controlled β d (cylinder o b τ) (fun q => a q.time q.space i j - a 0 o i j)) →
      ∀ m : ℕ,
      ∀ c : ℝ≥0, ∀ w g : ℝ → V → Matrix (Fin m) (Fin m) ℂ,
      (∀ y ∈ Metric.closedBall o (b : ℝ), w 0 y = 0) →
      (∀ t ∈ Icc 0 (τ : ℝ), tsupport (w t) ⊆ Metric.ball o (b : ℝ)) →
      ContinuousOn (fun q : ParabolicPoint V => w q.time q.space) (cylinder o b τ) →
      (∀ q ∈ cylinder o b τ, ContDiffAt ℝ 2 (w q.time) q.space ∧
        HasDerivWithinAt (fun t => w t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (w q.time)) q.space) +
            g q.time q.space) (Icc 0 τ) q.time) →
      Controlled β c (cylinder o b τ) (fun q => g q.time q.space) →
      ∀ q ∈ P(τ), ∀ y z : V,
        ‖fderiv ℝ (fderiv ℝ (w q.time)) q.space y z‖ ≤ (J*c : ℝ≥0) * ‖y‖ * ‖z‖ := by
  obtain ⟨d,hd,J,hJ⟩ := compact_whole_ball_hessian S hc hp hβ hβ'
  refine ⟨d,hd,J,?_⟩
  intro o b τ ht ht' a ha ha' hA m c w g hz hw hc' he hg
  exact direction (v := w) (hJ o b τ ht ht' _ ha a ha' hA c w g hz hw hc' he hg)

end KAWA.CompactWholeClient
