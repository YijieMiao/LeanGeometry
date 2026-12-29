module

import Prolong
import Mathlib.Util.AssertNoSorry

/-!
# Clients of the first prolongation

The last call applies the result twice. The data and principal matrix
are unchanged through both iterations.
-/

namespace KAWA.ProlongClient
open Set
open scoped Matrix.Norms.Elementwise ContDiff
open DifferentialGeometry.Analysis.Parabolic.Euclidean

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

assert_no_sorry prolongAux
#print axioms prolongAux
assert_no_sorry prolongSource
#print axioms prolongSource
assert_no_sorry contDiff_prolongAux
#print axioms contDiff_prolongAux
assert_no_sorry contDiff_prolongSource
#print axioms contDiff_prolongSource
assert_no_sorry LocallySmoothOnProduct.pair_derivative
#print axioms LocallySmoothOnProduct.pair_derivative
assert_no_sorry prolong_equation
#print axioms prolong_equation

example (Y : Z × V → (EU →L[ℝ] Z)) (p : Z × V × D) :
    prolongAux Y p = Y (p.1,p.2.1) := rfl

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (y : Z) (v : V) (w : D) :
    prolongSource a P Y (y,v,w) =
      (P (y,v), (fderiv ℝ P (y,v)).comp ((Y (y,v)).prod w) +
        ∑ i, ∑ j, ((fderiv ℝ (fun z ↦ a z i j) y).comp (Y (y,v))).smulRight
          ((w b(i)).2 b(j))) := rfl

example {Y : Z × V → (EU →L[ℝ] Z)} (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (prolongAux Y) :=
  contDiff_prolongAux hY

example {a : Z → M} {P : Z × V → F} {Y : Z × V → (EU →L[ℝ] Z)}
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (prolongSource a P Y) :=
  contDiff_prolongSource ha hP hY

variable {T : ℝ} {U : Set (EuclideanSpace ℝ ι)} {u : ℝ → EuclideanSpace ℝ ι → F}
  {y : ℝ → EuclideanSpace ℝ ι → Z}
local notation "J" => Icc (0 : ℝ) T

example (hu : LocallySmoothOnProduct J U u) (hU : IsOpen U) :
    LocallySmoothOnProduct J U (fun t z ↦ (u t z,fderiv ℝ (u t) z)) :=
  hu.pair_derivative hU

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y)
    (hT : 0 < T) (hU : IsOpen U)
    (hu : LocallySmoothOnProduct J U u) (hy : LocallySmoothOnProduct J U y)
    (he : ∀ t ∈ J, ∀ z ∈ U, HasDerivWithinAt (fun r ↦ u r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (u t)) z) +
        P (y t z,u t z,fderiv ℝ (u t) z)) J t)
    (hd : ∀ t ∈ J, ∀ z ∈ U, fderiv ℝ (y t) z = Y (y t z,u t z,fderiv ℝ (u t) z)) :
    let v := fun t z ↦ (u t z, fderiv ℝ (u t) z)
    LocallySmoothOnProduct J U v ∧
    ContDiff ℝ ∞ (prolongSource a P Y) ∧
    ContDiff ℝ ∞ (prolongAux Y) ∧
    (∀ t ∈ J, ∀ z ∈ U, HasDerivWithinAt (fun r ↦ v r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (v t)) z) +
        prolongSource a P Y (y t z,v t z,fderiv ℝ (v t) z)) J t) ∧
    (∀ t ∈ J, ∀ z ∈ U,
      fderiv ℝ (y t) z = prolongAux Y (y t z,v t z,fderiv ℝ (v t) z)) :=
  prolong_equation a P Y ha hP hY hT hU hu hy he hd

example (a : Z → M) (P : Z × V → F) (Y : Z × V → (EU →L[ℝ] Z))
    (ha : ContDiff ℝ ∞ a) (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y)
    (hT : 0 < T) (hU : IsOpen U)
    (hu : LocallySmoothOnProduct J U u) (hy : LocallySmoothOnProduct J U y)
    (he : ∀ t ∈ J, ∀ z ∈ U, HasDerivWithinAt (fun r ↦ u r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (u t)) z) +
        P (y t z,u t z,fderiv ℝ (u t) z)) J t)
    (hd : ∀ t ∈ J, ∀ z ∈ U, fderiv ℝ (y t) z = Y (y t z,u t z,fderiv ℝ (u t) z)) :
    let v := fun t z ↦ (u t z, fderiv ℝ (u t) z)
    let w := fun t z ↦ (v t z, fderiv ℝ (v t) z)
    let P₂ := prolongSource a (prolongSource a P Y) (prolongAux Y)
    LocallySmoothOnProduct J U w ∧ ContDiff ℝ ∞ P₂ ∧
    ∀ t ∈ J, ∀ z ∈ U, HasDerivWithinAt (fun r ↦ w r z)
      (matrixLap (a (y t z)) (fderiv ℝ (fderiv ℝ (w t)) z) +
        P₂ (y t z,w t z,fderiv ℝ (w t) z)) J t := by
  intro v w P₂
  obtain ⟨hv,hP',hY',he',hd'⟩ := prolong_equation a P Y ha hP hY hT hU hu hy he hd
  obtain ⟨hw,hP₂,_,he₂,_⟩ := prolong_equation a (prolongSource a P Y)
    (prolongAux Y) ha hP' hY' hT hU hv hy he' hd'
  exact ⟨hw,hP₂,he₂⟩

end KAWA.ProlongClient
