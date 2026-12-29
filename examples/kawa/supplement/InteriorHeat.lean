module

public import TruncateHeat
public import WholeHeat
import Mathlib.Tactic.Ring

/-!
# Interior estimates from the parabolic trace and bounded jets

The constants work simultaneously for all solutions. In particular the
solution norm need not include any Hölder term involving the real Hessian.
-/

public section
namespace KAWA.Cutoff
open Set Filter Matrix
open scoped Topology NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {ι : Type*} [Fintype ι] {α T R r C D : ℝ≥0}
local notation "EU" => EuclideanSpace ℝ ι
local notation "Q" => parabolicCylinder (Icc (0 : ℝ) T) (univ : Set EU)

variable [DecidableEq ι] [Nonempty ι]

/-- The real spatial gradient and Hessian on any strictly smaller ball have a
linear Hölder bound up to both time faces. The forcing is measured at the
same exponent as the conclusion. -/
theorem interior_heat_jets (A : Matrix ι ι ℝ) (hA : A.PosDef) (x : EU)
    (ha : 0 < α) (hl : α < 1) (hT : 0 < T) (hr : r < R) :
    ∃ M : ℝ≥0, ∀ C : ℝ≥0, ∀ u f : ℝ → EU → ℝ, u 0 = 0 →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      (∀ p ∈ cylinder x R T,
        let b := matrixLap A (fderiv ℝ (fderiv ℝ (u p.time)) p.space) + f p.time p.space
        ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space) b (Icc 0 T) p.time ∧
        ‖u p.time p.space‖ ≤ C ∧ ‖fderiv ℝ (u p.time) p.space‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (u p.time)) p.space‖ ≤ C ∧ ‖b‖ ≤ C) →
      Controlled α (M*C) (cylinder x r T) (lower u) ∧
      Controlled α (M*C) (cylinder x r T)
        (fun p => fderiv ℝ (fderiv ℝ (u p.time)) p.space) := by
  obtain ⟨B,hB⟩ := exists_bounded_truncation A x ha hl.le hT hr
  let D := spdHeatPotentialSchauderConst A hA α 1 1 T
  let H := max 16 ((5 + 2 / (R-r)) * 8)
  refine ⟨max H (B*D),?_⟩
  intro C u f hz hf hu
  constructor
  · let F := fun t y => matrixLap A (fderiv ℝ (fderiv ℝ (u t)) y) + f t y
    obtain ⟨w,he,_,hreg,hgauge⟩ :=
      bounded_continuation (C := C) (v := F) (u := u) (x := x) (R := R) hT hu
    have h : Controlled α (H*C) (cylinder x r T) (lower w) :=
      lower_of_bounded hl.le hr hreg hgauge
    have eq (p) (hp : p ∈ cylinder x r T) : lower u p = lower w p := by
      rw [lower,lower,he hp.1]
    have h' : (cylinder x r T).domRestrict (lower u) =
        (cylinder x r T).domRestrict (lower w) := funext fun p => eq _ p.property
    have hm := h.mono Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_left H (B*D)) (show 0 ≤ C by positivity))
    exact ⟨fun p hp => by rw [eq p hp]; exact hm.1 _ hp, h'.symm ▸ hm.2⟩
  obtain ⟨v,g,hv,he,hb,hg,hd⟩ := hB C u f hz hf hu
  have ht : 0 < (T : ℝ) := hT
  have hsol := Frozen.whole_heat_hessian (B := ↑(B*C)) (C := B*C)
    ha hl ht A hA v g hv (fun t ht z => hb.1 (parabolicPoint t z) ⟨ht,mem_univ _⟩)
    (continuousOn_iff_continuous_domRestrict.mpr (hb.2.continuous ha))
    (fun t ht z => (hd (parabolicPoint t z) ⟨ht,mem_univ _⟩).1)
    (fun t ht z => (hd (parabolicPoint t z) ⟨ht,mem_univ _⟩).2.hasDerivWithinAt)
    (fun t ht z => hg.1 (parabolicPoint t z) ⟨ht,mem_univ _⟩) hg.2
  let F := fun (w : ℝ → EU → ℝ) (p : ParabolicPoint EU) =>
    fderiv ℝ (fderiv ℝ (w p.time)) p.space
  have hh : Controlled α (B*C*D) Q (F v) :=
    ⟨fun p hp => hsol.1 p.time hp.1 p.space,hsol.2⟩
  have hq : cylinder x r T ⊆ Q := fun _ hp => ⟨hp.1,mem_univ _⟩
  have hm := hh.mono hq (show B*C*D ≤ max H (B*D) * C from
    (mul_right_comm B C D).le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have eq (p) (hp : p ∈ cylinder x r T) : F v p = F u p :=
    ((he _ hp).fderiv (𝕜 := ℝ)).fderiv_eq
  have h' : (cylinder x r T).domRestrict (F v) = (cylinder x r T).domRestrict (F u) :=
    funext fun p => eq _ p.property
  change Controlled α _ _ (F u)
  exact ⟨fun p hp => by rw [← eq p hp]; exact hm.1 _ hp, h' ▸ hm.2⟩

end KAWA.Cutoff
