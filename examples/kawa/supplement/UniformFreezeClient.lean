module

public import UniformFreezeCompact
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Util.AssertNoSorry

/-!
# Calls with a prescribed compact coefficient family

The final application treats a complex matrix-valued solution and uses
the stronger hypothesis that every principal matrix lies in the given
compact set. The radius and constant are selected before the matrix size.
-/

namespace KAWA.UniformFreezeClient
open Set Filter KAWA.Cutoff KAWA.Perturbed
open scoped NNReal Topology
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 1024

assert_no_sorry KAWA.Cutoff.uniform_perturbed_hessian_vector
#print axioms KAWA.Cutoff.uniform_perturbed_hessian_vector
assert_no_sorry KAWA.Cutoff.compact_perturbed_hessian
#print axioms KAWA.Cutoff.compact_perturbed_hessian
assert_no_sorry KAWA.Cutoff.compact_small_cylinder_hessian
#print axioms KAWA.Cutoff.compact_small_cylinder_hessian
assert_no_sorry KAWA.Cutoff.exists_compact_hessian_radius
#print axioms KAWA.Cutoff.exists_compact_hessian_radius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {β C D R r : ℝ≥0}
local notation "V" => EuclideanSpace ℝ ι
local notation "Aₘ" => Matrix ι ι ℝ

example (A : Aₘ) (ha : A.PosDef) (hβ : 0 < β) (hβ' : β < 1) (hr : r < R)
    (hk : perturbationFactor A ha β D 1 < 1) :
    ∃ J : ℝ≥0, ∀ o : V, ∀ s : ℝ≥0, 0 < s → s ≤ 1 → ∀ a : ℝ → V → Aₘ,
      (∀ q ∈ cylinder o R s, (a q.time q.space).PosDef) →
      (∀ i j, Controlled β D (cylinder o R s) (fun q => a q.time q.space i j - A i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → F,
      (∀ y ∈ Metric.closedBall o (R : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o R s) (lower v) →
      Controlled β c (cylinder o R s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o R s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      Controlled β (J*c) (cylinder o r s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  uniform_perturbed_hessian_vector A ha hβ hβ' hr hk

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ b r : ℝ≥0, r < b →
    ∃ J : ℝ≥0, ∀ o : V, ∀ s : ℝ≥0, 0 < s → s ≤ 1 → ∀ a : ℝ → V → Aₘ,
      a 0 o ∈ S → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
      (∀ i j, Controlled β d (cylinder o b s) (fun q => a q.time q.space i j - a 0 o i j)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → F,
      (∀ y ∈ Metric.closedBall o (b : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o b s) (lower v) →
      Controlled β c (cylinder o b s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o b s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      Controlled β (J*c) (cylinder o r s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  compact_perturbed_hessian S hc hp hβ hβ'

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ≥0), ∀ r : ℝ≥0, r < b →
    ∃ J : ℝ≥0, ∀ o : V, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      a 0 o ∈ S → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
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
      Controlled β (J*c) (cylinder o r s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  compact_small_cylinder_hessian S hc hp hβ hβ' L

example (S : Set Aₘ) (hc : IsCompact S) (hp : ∀ A ∈ S, A.PosDef)
    (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) (hr : 0 < R) :
    ∃ b : ℝ≥0, 0 < b ∧ b < R ∧
    ∃ J : ℝ≥0, ∀ o : V, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      a 0 o ∈ S → (∀ q ∈ cylinder o b s, (a q.time q.space).PosDef) →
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
      Controlled β (J*c) (cylinder o (b/2) s)
        (fun q => fderiv ℝ (fderiv ℝ (v q.time)) q.space) :=
  exists_compact_hessian_radius S hc hp hβ hβ' L hr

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
    (hβ : 0 < β) (hβ' : β < 1) (L : ℝ≥0) (hr : 0 < R) :
    ∃ b : ℝ≥0, 0 < b ∧ b < R ∧
    ∃ J : ℝ≥0, ∀ o : V, ∀ s : ℝ≥0, 0 < s → s ≤ b^2 → ∀ a : ℝ → V → Aₘ,
      (∀ q ∈ cylinder o b s, a q.time q.space ∈ S) →
      (∀ i j, LipschitzOnWith L (fun q : ParabolicPoint V => a q.time q.space i j)
        (cylinder o b s)) →
      ∀ m : ℕ,
      ∀ c : ℝ≥0, ∀ v g : ℝ → V → Matrix (Fin m) (Fin m) ℂ,
      (∀ y ∈ Metric.closedBall o (b : ℝ), v 0 y = 0) →
      Controlled β c (cylinder o b s) (lower v) →
      Controlled β c (cylinder o b s) (fun q => g q.time q.space) →
      (∀ q ∈ cylinder o b s, ContDiffAt ℝ 2 (v q.time) q.space ∧
        HasDerivWithinAt (fun t => v t q.space)
          (matrixLap (a q.time q.space) (fderiv ℝ (fderiv ℝ (v q.time)) q.space) +
            g q.time q.space) (Icc 0 s) q.time) →
      ∀ q ∈ cylinder o (b/2) s, ∀ y z : V,
        ‖fderiv ℝ (fderiv ℝ (v q.time)) q.space y z‖ ≤ (J*c : ℝ≥0) * ‖y‖ * ‖z‖ := by
  obtain ⟨b,hb,hb',J,hJ⟩ := exists_compact_hessian_radius S hc hp hβ hβ' L hr
  refine ⟨b,hb,hb',J,?_⟩
  intro o s hs hs' a ha hl m c v g hz hv hg hu
  have h₀ : a 0 o ∈ S := ha (parabolicPoint 0 o)
    ⟨⟨le_rfl,s.coe_nonneg⟩,Metric.mem_closedBall_self b.coe_nonneg⟩
  exact direction (v := v) (hJ o s hs hs' a h₀ (fun q hq => hp _ (ha q hq))
    hl c v g hz hv hg hu)

end KAWA.UniformFreezeClient
