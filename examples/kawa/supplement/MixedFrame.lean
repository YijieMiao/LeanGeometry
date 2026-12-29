module

public import IntrinsicOrderFrame
public import Mathlib.Analysis.Complex.Basic

/-!
# Mixed components of a complexified real covariant tensor

The slot type `true` is (1,0), with projection `(v − i Jv)/2`, and
`false` is (0,1), with projection `(v + i Jv)/2`. The component is
recorded on real vectors, so the resulting complex-valued map is real
multilinear. Its Hilbert norm uses every ordered tuple, with repetition,
from a real orthonormal basis of the background metric. Such a basis
also gives an orthonormal basis of the complexification.
-/

public section
noncomputable section
namespace KAWA.RealChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
local notation "Ten(" n ")" => (E [×n]→L[ℝ] ℝ)

/-- Coefficient of the real direction (`rotated = false`) or its image
under the complex structure in one projected argument. -/
@[expose] def mixedWeight (holomorphic rotated : Bool) : ℂ :=
  if rotated then (if holomorphic then -Complex.I else Complex.I) / 2 else 1 / 2

/-- Complexification and slotwise projection, expanded over the two
possible real directions in each slot. -/
@[expose] def mixedComponent (J : E →L[ℝ] E) (σ : Fin m → Bool) (T : Ten(m)) :
    E [×m]→L[ℝ] ℂ :=
  ∑ η : Fin m → Bool, (∏ i, mixedWeight (σ i) (η i)) •
    Complex.ofRealCLM.compContinuousMultilinearMap
      (T.compContinuousLinearMap (fun i ↦ if η i then J else ContinuousLinearMap.id ℝ E))

/-- Formula on a tuple of real vectors, including rank zero. -/
theorem mixedComponent_apply (J : E →L[ℝ] E) (σ : Fin m → Bool) (T : Ten(m))
    (v : Fin m → E) :
    mixedComponent J σ T v =
      ∑ η : Fin m → Bool, (∏ i, mixedWeight (σ i) (η i)) *
        (T (fun i ↦ if η i then J (v i) else v i) : ℂ) := by
  simp only [mixedComponent,sum_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have he : (fun i ↦ (if η i then J else ContinuousLinearMap.id ℝ E) (v i)) =
      (fun i ↦ if η i then J (v i) else v i) := by
    funext i
    cases η i <;> rfl
  rw [← he]
  rfl

variable [FiniteDimensional ℝ E]
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis Idx ℝ E

/-- Hilbert norm of the specified type component in a given real frame. -/
@[expose] def mixedFrameNorm (e : Frame) (J : E →L[ℝ] E) (σ : Fin m → Bool) (T : Ten(m)) : ℝ :=
  Real.sqrt (∑ a : Fin m → Idx, ‖mixedComponent J σ T (e ∘ a)‖ ^ 2)

/-- Norm of the projected complex tensor for the background metric.
As in `metricNorm`, the fallback value only concerns forms admitting
no orthonormal frame. -/
@[expose] def mixedNorm (b : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] E)
    (σ : Fin m → Bool) (T : Ten(m)) : ℝ := by
  classical
  exact if h : ∃ e : Frame, ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0
    then mixedFrameNorm h.choose J σ T else 0

end KAWA.RealChart
