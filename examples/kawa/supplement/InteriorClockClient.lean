module

public import InteriorClock
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Independent clients of the interior parabolic modulus

A test on a half-open lifespan uses bounds on the real spatial differential
and all coefficient entries, and proves the estimates for every closed
initial subinterval with the same constant.
-/

namespace KAWA.InteriorClient
open Set KAWA.Interior
open scoped NNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ

assert_no_sorry KAWA.Interior.exists_interior_clock
#print axioms KAWA.Interior.exists_interior_clock
assert_no_sorry KAWA.Interior.exists_interior_control
#print axioms KAWA.Interior.exists_interior_control

example {r R : ℝ} (hr : r < R) (A₀ B₀ N₀ L₀ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (o : EU) (I : Set ℝ), I.OrdConnected →
      ∀ (A : ℝ → EU → M) (w g : ℝ → EU → F),
      (∀ z ∈ I, LipschitzOnWith L₀ (w z) (Metric.ball o R)) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖w z y‖ ≤ N₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, (A z y).PosDef) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ∀ i, A z y i i ≤ A₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖g z y‖ ≤ B₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ContDiffAt ℝ 2 (w z) y) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, HasDerivWithinAt (fun q => w q y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) I z) →
      (∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ Metric.closedBall o r,
        dist (w t x) (w s x) ≤ C * Real.sqrt |t-s|) ∧
      LipschitzOnWith C (fun p : ParabolicPoint EU => w p.time p.space)
        (parabolicCylinder I (Metric.closedBall o r)) :=
  exists_interior_clock hr A₀ B₀ N₀ L₀

example {r R : ℝ} (hr : r < R) (A₀ B₀ N₀ L₀ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (o : EU) (I : Set ℝ), I.OrdConnected →
      ∀ (A : ℝ → EU → M) (w g : ℝ → EU → F),
      (∀ z ∈ I, LipschitzOnWith L₀ (w z) (Metric.ball o R)) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖w z y‖ ≤ N₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, (A z y).PosDef) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ∀ i, A z y i i ≤ A₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ‖g z y‖ ≤ B₀) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, ContDiffAt ℝ 2 (w z) y) →
      (∀ z ∈ I, ∀ y ∈ Metric.ball o R, HasDerivWithinAt (fun q => w q y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) I z) →
      ∀ α : ℝ≥0, α ≤ 1 → Cutoff.Controlled α C
        (parabolicCylinder I (Metric.closedBall o r)) (fun p => w p.time p.space) :=
  exists_interior_control hr A₀ B₀ N₀ L₀

example {r R : ℝ≥0} (hr : r < R) (A₀ B₀ N₀ L₀ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ T : ℝ, ∀ (o : EU) (A : ℝ → EU → M) (w g : ℝ → EU → F),
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), ‖fderiv ℝ (w z) y‖ ≤ L₀) →
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), ‖w z y‖ ≤ N₀) →
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), (A z y).PosDef) →
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), ∀ i j, ‖A z y i j‖ ≤ A₀) →
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), ‖g z y‖ ≤ B₀) →
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), ContDiffAt ℝ 2 (w z) y) →
      (∀ z ∈ Ico 0 T, ∀ y ∈ Metric.ball o (R : ℝ), HasDerivWithinAt (fun q => w q y)
        (matrixLap (A z y) (fderiv ℝ (fderiv ℝ (w z)) y) + g z y) (Ico 0 T) z) →
      ∀ α : ℝ≥0, α ≤ 1 → ∀ S : ℝ≥0, (S : ℝ) < T →
        Cutoff.Controlled α C (Cutoff.cylinder o r S) (fun p => w p.time p.space) := by
  obtain ⟨C,hC⟩ := exists_interior_control (ι := ι) (F := F) (NNReal.coe_lt_coe.mpr hr)
    A₀ B₀ N₀ L₀
  refine ⟨C,?_⟩
  intro T o A w g hl hN hA ha hf hu ht α hα S hS
  have hLip (z : ℝ) (hz : z ∈ Ico 0 T) :
      LipschitzOnWith L₀ (w z) (Metric.ball o (R : ℝ)) :=
    (convex_ball o (R : ℝ)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => (hu z hz y hy).differentiableAt two_ne_zero)
      (fun y hy => NNReal.coe_le_coe.mp (hl z hz y hy))
  have hb := hC o (Ico 0 T) ordConnected_Ico A w g hLip hN hA
    (fun z hz y hy i => (le_abs_self _).trans (ha z hz y hy i i)) hf hu ht α hα
  exact hb.mono (fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hS⟩,hp.2⟩) le_rfl

end KAWA.InteriorClient
