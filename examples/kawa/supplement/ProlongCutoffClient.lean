module

import ProlongCutoff
import Mathlib.Util.AssertNoSorry

/-!
# The prolonged source fits the squared-cutoff identity
-/

namespace KAWA.ProlongCutoffClient
open scoped Matrix.Norms.Elementwise ContDiff

variable {ι : Type*} [Fintype ι] {F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "EU" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "V" => (F × (EU →L[ℝ] F))
local notation "D" => (EU →L[ℝ] V)

assert_no_sorry prolongCutoff
#print axioms prolongCutoff
assert_no_sorry contDiff_prolongCutoff
#print axioms contDiff_prolongCutoff
assert_no_sorry prolongSource_smul_sub
#print axioms prolongSource_smul_sub
assert_no_sorry prolongSource_sq_smul
#print axioms prolongSource_sq_smul

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (y : Z) (v : V) (w : D) (c : ℝ) :
    prolongCutoff a P Y ((y,v,c),w) =
      c • prolongSource a P Y (y,v,w) + (c^2 - c) • prolongSource a P Y (y,v,0) := rfl

example {a : Z → M} {P : Z × V → F} {Y : Z × V → (EU →L[ℝ] Z)}
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (prolongCutoff a P Y) :=
  contDiff_prolongCutoff ha hP hY

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (y : Z) (v : V) (w : D) (c : ℝ) :
    prolongSource a P Y (y,v,c • w) - prolongSource a P Y (y,v,0) =
      c • (prolongSource a P Y (y,v,w) - prolongSource a P Y (y,v,0)) :=
  prolongSource_smul_sub a P Y y v w c

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (y : Z) (v : V) (w : D) (c : ℝ) :
    c ^ 2 • prolongSource a P Y (y,v,w) = prolongCutoff a P Y ((y,v,c),c • w) :=
  prolongSource_sq_smul a P Y y v w c

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y) :
    ∃ Q : (Z × V × ℝ) × D → V, ContDiff ℝ 1 Q ∧ ∀ (y : Z) (v : V) (w : D) (c : ℝ),
      c ^ 2 • prolongSource a P Y (y,v,w) = Q ((y,v,c),c • w) :=
  ⟨prolongCutoff a P Y, (contDiff_prolongCutoff ha hP hY).of_le (by simp),
    prolongSource_sq_smul a P Y⟩

end KAWA.ProlongCutoffClient
