module

public import FreezeInteriorVector
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic

/-!
# Independent calls to the variable-coefficient interior estimates

The scalar and matrix calls each choose a small enough spatial radius under a prescribed
ceiling and estimate the Hessian on the concentric half ball.
-/

namespace KAWA.FreezeInteriorClient
open Set Filter KAWA.Cutoff KAWA.Perturbed
open scoped NNReal Topology
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Frozen.whole_perturbed_hessian
#print axioms KAWA.Frozen.whole_perturbed_hessian
assert_no_sorry KAWA.Cutoff.interior_perturbed_hessian
#print axioms KAWA.Cutoff.interior_perturbed_hessian
assert_no_sorry KAWA.Cutoff.control_sub_center
#print axioms KAWA.Cutoff.control_sub_center
assert_no_sorry KAWA.Cutoff.small_cylinder_hessian
#print axioms KAWA.Cutoff.small_cylinder_hessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {β C D L R r : ℝ≥0} {T B : ℝ}
local notation "V" => EuclideanSpace ℝ ι
local notation "Aₘ" => Matrix ι ι ℝ
local notation "P" => parabolicCylinder (Icc (0 : ℝ) T) (univ : Set V)

example (hβ : 0 < β) (hβ' : β < 1) (ht : 0 < T) (ht' : T ≤ 1)
    (A : Aₘ) (ha : A.PosDef) (a : ℝ → V → Aₘ)
    (hp : ∀ s ∈ Icc 0 T, ∀ y, (a s y).PosDef)
    (hd : ∀ i j, Controlled β D P (fun q => a q.time q.space i j - A i j))
    (hk : perturbationFactor A ha β D 1 < 1)
    (u f : ℝ → V → ℝ) (hz : u 0 = 0)
    (hb : ∀ s ∈ Icc 0 T, ∀ y, ‖u s y‖ ≤ B)
    (hc : ContinuousOn (fun q : ParabolicPoint V => u q.time q.space) P)
    (hs : ∀ s ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (u s) y)
    (hu : ∀ s ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun t => u t y)
      (matrixLap (a s y) (fderiv ℝ (fderiv ℝ (u s)) y) + f s y) (Icc 0 T) s)
    (hf : Controlled β C P (fun q => f q.time q.space)) :
    Controlled β (C / (1 - perturbationFactor A ha β D 1) *
      spdHeatPotentialSchauderConst A ha β 1 1 1) P
      (fun q => fderiv ℝ (fderiv ℝ (u q.time)) q.space) :=
  Frozen.whole_perturbed_hessian hβ hβ' ht ht' A ha a hp hd hk u f hz hb hc hs hu hf

example (o : V) (A : Aₘ) (ha : A.PosDef) (hβ : 0 < β) (hβ' : β < 1) (hr : r < R)
    (hk : perturbationFactor A ha β D 1 < 1) :
    ∃ K : ℝ≥0, ∀ s : ℝ≥0, 0 < s → s ≤ 1 → ∀ a : ℝ → V → Aₘ,
      (∀ q ∈ cylinder o R s, (a q.time q.space).PosDef) →
      (∀ i j, Controlled β D (cylinder o R s) (fun q => a q.time q.space i j - A i j)) →
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → ℝ,
      (∀ y ∈ Metric.closedBall o (R : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o R s) (lower v) →
      Controlled β c (cylinder o R s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o R s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      Controlled β (K*c) (cylinder o r s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  interior_perturbed_hessian o A ha hβ hβ' hr hk

example {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {b : ParabolicPoint X → Y} {s : ℝ≥0} (o : X) (hβ : β ≤ 1) (hs : s ≤ R^2)
    (hb : LipschitzOnWith L b (cylinder o R s)) :
    Controlled β (gain β (R^2) * L) (cylinder o R s)
      (fun q => b q - b (parabolicPoint 0 o)) :=
  control_sub_center o hβ hs hb

example (A : Aₘ) (ha : A.PosDef) (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ≥0), ∀ (o : V) (r : ℝ≥0), r < b →
    ∃ K : ℝ≥0, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      a 0 o = A → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun q : ParabolicPoint V => a q.time q.space i j)
        (cylinder o b s)) →
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → ℝ,
      (∀ y ∈ Metric.closedBall o (b : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o b s) (lower v) →
      Controlled β c (cylinder o b s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o b s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      Controlled β (K*c) (cylinder o r s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  small_cylinder_hessian A ha hβ hβ' L

example (A : Aₘ) (ha : A.PosDef) (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) (o : V)
    (hr : 0 < R) :
    ∃ b : ℝ≥0, 0 < b ∧ b < R ∧
    ∃ K : ℝ≥0, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      a 0 o = A → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun q : ParabolicPoint V => a q.time q.space i j)
        (cylinder o b s)) →
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → ℝ,
      (∀ y ∈ Metric.closedBall o (b : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o b s) (lower v) →
      Controlled β c (cylinder o b s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o b s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      ∀ q ∈ cylinder o (b/2) s, ‖fderiv ℝ (fderiv ℝ (v q.time)) q.space‖ ≤ (K*c : ℝ≥0) := by
  obtain ⟨b,hb,hb'⟩ := ((small_cylinder_hessian A ha hβ hβ' L).and
    (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨K,hK⟩ := hb o (b/2) (half_lt_self hb'.1)
  refine ⟨b,hb'.1,hb'.2,K,?_⟩
  intro s hs hs' a h₀ hp hl c v g hz hv hg hu
  exact (hK s hs hs' a h₀ hp hl c v g hz hv hg hu).1

assert_no_sorry KAWA.Cutoff.small_cylinder_hessian_vector
#print axioms KAWA.Cutoff.small_cylinder_hessian_vector

example (A : Aₘ) (ha : A.PosDef) (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ≥0), ∀ (o : V) (r : ℝ≥0), r < b →
    ∃ K : ℝ≥0, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      a 0 o = A → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun q : ParabolicPoint V => a q.time q.space i j)
        (cylinder o b s)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → F,
      (∀ y ∈ Metric.closedBall o (b : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o b s) (lower v) →
      Controlled β c (cylinder o b s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o b s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      Controlled β (K*c) (cylinder o r s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  small_cylinder_hessian_vector A ha hβ hβ' L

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

example (m : ℕ) (A : Aₘ) (ha : A.PosDef) (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) (o : V)
    (hr : 0 < R) :
    ∃ b : ℝ≥0, 0 < b ∧ b < R ∧
    ∃ K : ℝ≥0, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      a 0 o = A → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
      (∀ i j, LipschitzOnWith L (fun q : ParabolicPoint V => a q.time q.space i j)
        (cylinder o b s)) →
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → Matrix (Fin m) (Fin m) ℂ,
      (∀ y ∈ Metric.closedBall o (b : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o b s) (lower v) →
      Controlled β c (cylinder o b s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o b s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      ∀ q ∈ cylinder o (b/2) s, ∀ y z : V,
        ‖fderiv ℝ (fderiv ℝ (v q.time)) q.space y z‖ ≤ (K*c : ℝ≥0) * ‖y‖ * ‖z‖ := by
  obtain ⟨b,hb,hb'⟩ := ((small_cylinder_hessian_vector A ha hβ hβ' L).and
    (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨K,hK⟩ := hb o (b/2) (half_lt_self hb'.1)
  refine ⟨b,hb'.1,hb'.2,K,?_⟩
  intro s hs hs' a h₀ hp hl c v g hz hv hg hu
  exact direction (v := v) (hK s hs hs' a h₀ hp hl c v g hz hv hg hu)

end KAWA.FreezeInteriorClient
