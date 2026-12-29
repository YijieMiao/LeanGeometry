module

public import WholeHeat
import Mathlib.Util.AssertNoSorry

/-!
# Clients of the whole-space comparison and real Hessian estimate

The comparison client obtains uniqueness with nonzero initial values.
The second client asks for the real operator norm on a closed slab.
-/

namespace KAWA.WholeHeatClient
open Set KAWA.Frozen
open scoped NNReal
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S M N : ℝ}
local notation "V" => EuclideanSpace ℝ ι
local notation "J" => Icc (0 : ℝ) S
local notation "P" => parabolicCylinder J (univ : Set V)

assert_no_sorry KAWA.Frozen.whole_heat_le
#print axioms KAWA.Frozen.whole_heat_le
assert_no_sorry KAWA.Frozen.whole_heat_hessian
#print axioms KAWA.Frozen.whole_heat_hessian

example (A : Matrix ι ι ℝ) (hA : A.PosDef) (u v f : ℝ → V → ℝ)
    (hz : ∀ y, u 0 y ≤ v 0 y)
    (hb : ∀ s ∈ J, ∀ y, u s y - v s y ≤ M)
    (hu : ContinuousOn (fun p : ParabolicPoint V => u p.time p.space) P)
    (hv : ContinuousOn (fun p : ParabolicPoint V => v p.time p.space) P)
    (su : ∀ s ∈ J, ∀ y, ContDiffAt ℝ 2 (u s) y)
    (sv : ∀ s ∈ J, ∀ y, ContDiffAt ℝ 2 (v s) y)
    (du : ∀ s ∈ J, ∀ y, HasDerivWithinAt (fun r => u r y)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u s)) y) + f s y) J s)
    (dv : ∀ s ∈ J, ∀ y, HasDerivWithinAt (fun r => v r y)
      (matrixLap A (fderiv ℝ (fderiv ℝ (v s)) y) + f s y) J s) :
    ∀ s ∈ J, ∀ y, u s y ≤ v s y :=
  whole_heat_le A hA hz hb hu hv su sv du dv

example (A : Matrix ι ι ℝ) (hA : A.PosDef) (f u v : ℝ → V → ℝ)
    (hz : u 0 = v 0)
    (hb : ∀ s ∈ J, ∀ y, |u s y - v s y| ≤ M)
    (hu : ContinuousOn (fun p : ParabolicPoint V => u p.time p.space) P)
    (hv : ContinuousOn (fun p : ParabolicPoint V => v p.time p.space) P)
    (su : ∀ s ∈ J, ∀ y, ContDiffAt ℝ 2 (u s) y)
    (sv : ∀ s ∈ J, ∀ y, ContDiffAt ℝ 2 (v s) y)
    (du : ∀ s ∈ J, ∀ y, HasDerivWithinAt (fun r => u r y)
      (matrixLap A (fderiv ℝ (fderiv ℝ (u s)) y) + f s y) J s)
    (dv : ∀ s ∈ J, ∀ y, HasDerivWithinAt (fun r => v r y)
      (matrixLap A (fderiv ℝ (fderiv ℝ (v s)) y) + f s y) J s) :
    EqOn u v J := by
  have h₁ := whole_heat_le A hA (by simp [hz]) (B := M)
    (fun s hs y => (le_abs_self _).trans (hb s hs y)) hu hv su sv du dv
  have h₂ := whole_heat_le A hA (by simp [hz]) (B := M)
    (fun s hs y => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hb s hs y))
    hv hu sv su dv du
  exact fun s hs => funext fun y => le_antisymm (h₁ s hs y) (h₂ s hs y)

variable [Nonempty ι] {β D : ℝ≥0}

example (ha : 0 < β) (hl : β < 1) (hS : 0 < S)
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (w g : ℝ → V → ℝ)
    (hz : w 0 = 0)
    (hb : ∀ s ∈ J, ∀ y, ‖w s y‖ ≤ N)
    (hc : ContinuousOn (fun p : ParabolicPoint V => w p.time p.space) P)
    (hs : ∀ s ∈ J, ∀ y, ContDiffAt ℝ 2 (w s) y)
    (hd : ∀ s ∈ J, ∀ y, HasDerivWithinAt (fun r => w r y)
      (matrixLap A (fderiv ℝ (fderiv ℝ (w s)) y) + g s y) J s)
    (hg : ∀ s ∈ J, ∀ y, ‖g s y‖ ≤ D)
    (hh : HolderWith D β ((P).domRestrict fun p => g p.time p.space)) :
    (∀ s ∈ J, ∀ y, ‖fderiv ℝ (fderiv ℝ (w s)) y‖ ≤
      ↑(D * spdHeatPotentialSchauderConst A hA β 1 1 S)) ∧
    HolderWith (D * spdHeatPotentialSchauderConst A hA β 1 1 S) β
      ((P).domRestrict fun p => fderiv ℝ (fderiv ℝ (w p.time)) p.space) :=
  whole_heat_hessian ha hl hS A hA w g hz hb hc hs hd hg hh

end KAWA.WholeHeatClient
