module

public import ClosedLower
public import JetGlobal
import all JetGlobal
import all CutoffError
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Ring

/-!
# Localizing the real heat operator on closed time cylinders

The forcing for the compactly supported solution has a full Hölder bound
from the original forcing and the bounded derivatives alone. The construction
does not assume any Hölder bound for individual second derivatives.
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

private theorem control_mul {E : Type*} [NormedAddCommGroup E] {A : Set (ParabolicPoint E)}
    {v w : ParabolicPoint E → ℝ} (hv : Controlled α C A v) (hw : Controlled α D A w) :
    Controlled α (2 * (2 * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖₊ * C) * D)
      A (fun p => v p * w p) := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have h : Controlled α ‖L‖₊ A (fun _ => L) := ⟨fun _ _ => le_rfl,HolderWith.const⟩
  exact (h.apply hv).apply hw

private theorem control_difference {E : Type*} [NormedAddCommGroup E]
    {A : Set (ParabolicPoint E)} {v w z : ParabolicPoint E → ℝ}
    (hv : Controlled α C A v) (hw : Controlled α D A w)
    (he : ∀ p ∈ A, z p = v p - w p) : Controlled α (C+D) A z := by
  constructor
  · intro p hp
    rw [he _ hp, NNReal.coe_add]
    exact (norm_sub_le _ _).trans (add_le_add (hv.1 _ hp) (hw.1 _ hp))
  · have hn : HolderWith D α (A.domRestrict fun p => -w p) := by
      intro p q
      change edist (-w p.val) (-w q.val) ≤ _
      rw [edist_neg_neg]
      exact hw.2 p q
    have h : A.domRestrict z = A.domRestrict v + A.domRestrict (fun p => -w p) := by
      funext p
      exact (he _ p.property).trans (sub_eq_add_neg _ _)
    rw [h]
    exact hv.2.add hn

/-- Localize a classical solution. The cost is linear in the common bound
for the forcing and the derivatives and is uniform over solutions. -/
theorem exists_bounded_truncation (A : Matrix ι ι ℝ) (x : EU)
    (ha : 0 < α) (hl : α ≤ 1) (hT : 0 < T) (hr : r < R) :
    ∃ M : ℝ≥0, ∀ C : ℝ≥0, ∀ u f : ℝ → EU → ℝ, u 0 = 0 →
      Controlled α C (cylinder x R T) (fun p => f p.time p.space) →
      (∀ p ∈ cylinder x R T,
        let b := matrixLap A (fderiv ℝ (fderiv ℝ (u p.time)) p.space) + f p.time p.space
        ContDiffAt ℝ 2 (u p.time) p.space ∧
        HasDerivWithinAt (fun t => u t p.space) b (Icc 0 T) p.time ∧
        ‖u p.time p.space‖ ≤ C ∧ ‖fderiv ℝ (u p.time) p.space‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (u p.time)) p.space‖ ≤ C ∧ ‖b‖ ≤ C) →
      ∃ v g : ℝ → EU → ℝ, v 0 = 0 ∧
        (∀ p ∈ cylinder x r T, v p.time =ᶠ[𝓝 p.space] u p.time) ∧
        Controlled α (M*C) Q (fun p => v p.time p.space) ∧
        Controlled α (M*C) Q (fun p => g p.time p.space) ∧
        ∀ p ∈ Q, ContDiffAt ℝ 2 (v p.time) p.space ∧
          HasDerivAt (fun t => v t p.space)
            (matrixLap A (fderiv ℝ (fderiv ℝ (v p.time)) p.space) + g p.time p.space)
              p.time := by
  obtain ⟨d,hrd,hd⟩ := exists_between hr
  obtain ⟨b,hdb,hb⟩ := exists_between hd
  obtain ⟨s,hbs,hs⟩ := exists_between hb
  let χ : ContDiffBump x := ⟨d,b,lt_of_le_of_lt r.coe_nonneg hrd,hdb⟩
  let a := fun (_ : ℝ) (_ : EU) => A
  obtain ⟨P,hP⟩ := of_spatial (T := T) (x := x) (R := s) hl (g := χ) χ.contDiff
  obtain ⟨D,hD⟩ := exists_cutoff_coefficient_bound (R := s) (T := T) (M := 0) x a
    (χ := χ) χ.contDiff ha hl (fun _ _ => HolderWith.const)
  have buffer : ∀ z ∈ Metric.closedBall x (b : ℝ), ∀ y ∈ (univ : Set EU),
      dist y z ≤ (s : ℝ) - b → y ∈ Metric.closedBall x (s : ℝ) := by
    intro z hz y _ hy
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle y z x).trans ((add_le_add hy (Metric.mem_closedBall.mp hz)).trans_eq
      (sub_add_cancel _ _))
  obtain ⟨B,hB⟩ := extend_control (F := ℝ) (sub_pos.mpr (show (b : ℝ) < s from hbs))
    buffer α
  let H := max 16 ((5 + 2 / (R-s)) * 8)
  let P' := 2 * (2 * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖₊ * P)
  let V := P' * H
  let G := P' + 2 * D * H
  refine ⟨B * max V G,?_⟩
  intro C u f hz hf hu
  let F := fun t y => matrixLap A (fderiv ℝ (fderiv ℝ (u t)) y) + f t y
  obtain ⟨w,he,hw,hreg,hgauge⟩ :=
    bounded_continuation (C := C) (v := F) (u := u) (x := x) (R := R) hT hu
  have hlower : Controlled α (H*C) (cylinder x s T) (lower w) :=
    lower_of_bounded hl hs hreg hgauge
  let v := fun t => (χ : EU → ℝ) * w t
  let g := fun t y => deriv (fun q => v q y) t -
    matrixLap A (fderiv ℝ (fderiv ℝ (v t)) y)
  have off (y : EU) (hy : y ∉ Metric.closedBall x (b : ℝ)) :
      (∀ t, v t =ᶠ[𝓝 y] 0) ∧ (fun t => v t y) = 0 := by
    have h : ∀ t, v t =ᶠ[𝓝 y] 0 := by
      intro t
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz'
      have hlt : (b : ℝ) < dist z x := lt_of_not_ge (fun h => hz' (Metric.mem_closedBall.mpr h))
      change χ z * w t z = 0
      rw [χ.zero_of_le_dist hlt.le,zero_mul]
    exact ⟨h,funext fun t => (h t).self_of_nhds⟩
  refine ⟨v,g,?_,?_,?_,?_,?_⟩
  · have h : w 0 = u 0 := he (left_mem_Icc.mpr T.coe_nonneg)
    simp [v,h,hz]
  · intro p hp
    have ht : w p.time = u p.time := he hp.1
    have hχ := χ.eventuallyEq_one_of_mem_ball (x := p.space)
      (Metric.closedBall_subset_ball (show (r : ℝ) < d from hrd) hp.2)
    filter_upwards [hχ] with z hz'
    change χ z * w p.time z = u p.time z
    rw [ht,hz',Pi.one_apply,one_mul]
  · have hv : Controlled α (H*C) (cylinder x s T) (fun p => w p.time p.space) := by
      constructor
      · intro p hp
        exact (norm_fst_le (lower w p)).trans (hlower.1 _ hp)
      · intro p q
        exact (le_max_left _ _).trans (hlower.2 p q)
    have h := control_mul hP hv
    change Controlled α (P'*(H*C)) (cylinder x s T) (fun p => v p.time p.space) at h
    rw [← mul_assoc] at h
    rw [mul_assoc B]
    exact hB T _ _ (h.mono Subset.rfl (mul_le_mul_of_nonneg_right (le_max_left V G) (by positivity)))
      (fun p _ hy => ((off _ hy).1 _).self_of_nhds)
  · have h : Controlled α (P'*C + 2 * D * (H*C)) (cylinder x s T)
        (fun p => g p.time p.space) := by
      apply control_difference (control_mul hP (hf.mono (cylinder_mono hs.le le_rfl) le_rfl))
        (hD.apply hlower)
      intro p hp
      have hp' := cylinder_mono hs.le le_rfl hp
      have eq : w p.time = u p.time := he hp.1
      have hdt := hw p hp'
      dsimp only [F] at hdt
      rw [← eq] at hdt
      exact cutoff_identity a (v := w) (χ := χ) (p := p) χ.contDiffAt
        (hreg.1 p hp') hdt
    rw [← mul_assoc (2*D),← add_mul] at h
    rw [mul_assoc B]
    apply hB T _ _ (h.mono Subset.rfl (mul_le_mul_of_nonneg_right (le_max_right V G) (by positivity)))
    intro p _ hy
    obtain ⟨hs',ht⟩ := off _ hy
    have hh := ((hs' p.time).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    simp [g,ht,hh,matrixLap]
  · intro p hp
    have hj : ContDiffAt ℝ 2 (v p.time) p.space ∧
        DifferentiableAt ℝ (fun t => v t p.space) p.time := by
      by_cases h : p.space ∈ Metric.closedBall x (b : ℝ)
      · have hp' : p ∈ cylinder x R T :=
          ⟨hp.1,Metric.closedBall_subset_closedBall (show (b : ℝ) ≤ R from hb.le) h⟩
        exact ⟨χ.contDiffAt.mul (hreg.1 _ hp'),
          ((hw _ hp').const_mul (χ p.space)).differentiableAt⟩
      · obtain ⟨hs',ht⟩ := off _ h
        exact ⟨contDiffAt_const.congr_of_eventuallyEq (hs' _),by rw [ht]; exact differentiableAt_const _⟩
    refine ⟨hj.1,?_⟩
    dsimp only [g]
    rw [add_sub_cancel]
    exact hj.2.hasDerivAt

end KAWA.Cutoff
