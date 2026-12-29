module

public import Prolong
import Mathlib.Tactic.Module

/-!
# Smooth source after applying a squared cutoff to the prolonged field

The derivative of the prolonged value occurs affinely in its source.
Consequently one factor of the cutoff may be moved inside that argument
without dividing by the cutoff. The identities hold also on its zero set.
-/

public section
noncomputable section
namespace KAWA
open scoped Matrix.Norms.Elementwise ContDiff

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {ι : Type*} [Fintype ι] {F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "V" => (F × (EU →L[ℝ] F))
local notation "D" => (EU →L[ℝ] V)
local notation "b(" i ")" => (EuclideanSpace.basisFun ι ℝ i)

/-- The rescaled source takes the gradient after multiplication by one
copy of the cutoff. The cutoff is retained as a real parameter. -/
@[expose] def prolongCutoff (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (q : (Z × V × ℝ) × D) : V :=
  q.1.2.2 • prolongSource a P Y (q.1.1,q.1.2.1,q.2) +
    (q.1.2.2 ^ 2 - q.1.2.2) • prolongSource a P Y (q.1.1,q.1.2.1,0)

theorem contDiff_prolongCutoff {a : Z → M} {P : Z × V → F} {Y : Z × V → (EU →L[ℝ] Z)}
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (prolongCutoff a P Y) := by
  have h := contDiff_prolongSource ha hP hY
  have hc : ContDiff ℝ ∞ (fun q : (Z × V × ℝ) × D ↦ q.1.2.2) := contDiff_fst.snd.snd
  exact (hc.smul (h.comp (contDiff_fst.fst.prodMk
    (contDiff_fst.snd.fst.prodMk contDiff_snd)))).add
    (((hc.pow 2).sub hc).smul (h.comp (contDiff_fst.fst.prodMk
      (contDiff_fst.snd.fst.prodMk contDiff_const))))

omit [Fintype ι] in
private theorem split_differential (A : (Z × V) →L[ℝ] F) (B : EU →L[ℝ] Z)
    (w : D) (c : ℝ) :
    A.comp (B.prod (c • w)) - A.comp (B.prod (0 : D)) =
      c • (A.comp (B.prod w) - A.comp (B.prod (0 : D))) := by
  ext x
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply]
  rw [← map_sub, ← map_sub, ← map_smul A c]
  apply congrArg A
  ext <;> simp

private theorem split_coefficient (A : ι → ι → (EU →L[ℝ] ℝ)) (w : D) (c : ℝ) :
    (∑ i, ∑ j, (A i j).smulRight (((c • w) b(i)).2 b(j))) =
      c • ∑ i, ∑ j, (A i j).smulRight ((w b(i)).2 b(j)) := by
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext x
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, Prod.smul_snd]
  exact smul_comm _ _ _

/-- Affine dependence of the prolonged source on the new derivative. -/
theorem prolongSource_smul_sub (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (y : Z) (v : V) (w : D) (c : ℝ) :
    prolongSource a P Y (y,v,c • w) - prolongSource a P Y (y,v,0) =
      c • (prolongSource a P Y (y,v,w) - prolongSource a P Y (y,v,0)) := by
  apply Prod.ext
  · simp [prolongSource]
  let A := fun i j ↦ (fderiv ℝ (fun z ↦ a z i j) y).comp (Y (y,v))
  have he : (∑ i, ∑ j, (A i j).smulRight (((0 : D) b(i)).2 b(j))) = 0 := by simp
  simp only [prolongSource,Prod.snd_sub,Prod.smul_snd]
  rw [he,add_zero, split_coefficient A, add_sub_right_comm, add_sub_right_comm _ _
    ((fderiv ℝ P (y,v)).comp ((Y (y,v)).prod (0 : D))), split_differential, smul_add]

/-- Conversion to the squared-cutoff source with no restriction on the
sign or zero set of the scalar. -/
theorem prolongSource_sq_smul (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (y : Z) (v : V) (w : D) (c : ℝ) :
    c ^ 2 • prolongSource a P Y (y,v,w) = prolongCutoff a P Y ((y,v,c),c • w) := by
  have h := sub_eq_iff_eq_add.mp (prolongSource_smul_sub a P Y y v w c)
  simp only [prolongCutoff,h]
  module

end KAWA
