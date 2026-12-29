module

public import MixedFrame
import Mathlib.Tactic.Ring

/-!
# Isometry invariance of the mixed Hilbert norms

For a real tensor projected to a prescribed complex type, the sum of
squared moduli in a real orthonormal frame is the sum of the squared
Hilbert norms of its real and imaginary parts. Both summands are
independent of that frame. The projection commutes with any pullback
intertwining the two complex structures, including rank zero.
-/

public section
noncomputable section
namespace KAWA.RealChart

open Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
local notation "Ten(" k ")" => (E [×k]→L[ℝ] ℝ)
local notation "Lin" => (E →L[ℝ] E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- Naturality of the projected component under a real linear map
intertwining the endomorphisms used for projection. -/
theorem mixedComponent_change {T S : Ten(m)} {L J J' : Lin}
    (hJ : ∀ v, L (J v) = J' (L v)) (hT : ∀ w, T w = S (L ∘ w))
    (σ : Fin m → Bool) (w : Fin m → E) :
    mixedComponent J σ T w = mixedComponent J' σ S (L ∘ w) := by
  rw [mixedComponent_apply,mixedComponent_apply]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have he : L ∘ (fun i ↦ if η i then J (w i) else w i) =
      (fun i ↦ if η i then J' ((L ∘ w) i) else (L ∘ w) i) := by
    funext i
    simp only [comp_apply]
    cases η i
    · rfl
    · exact hJ _
  rw [hT,he]

variable [FiniteDimensional ℝ E]
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis Idx ℝ E

omit [FiniteDimensional ℝ E] in
private theorem complex_components (e : Frame) (F : E [×m]→L[ℝ] ℂ) :
    (∑ a : Fin m → Idx, ‖F (e ∘ a)‖ ^ 2) =
      frameNorm e (Complex.reCLM.compContinuousMultilinearMap F) ^ 2 +
      frameNorm e (Complex.imCLM.compContinuousMultilinearMap F) ^ 2 := by
  rw [frameNorm,frameNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖F (e ∘ i)‖ ^ 2 = (F (e ∘ i)).re ^ 2 + (F (e ∘ i)).im ^ 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

/-- Any two real orthonormal frames give the same mixed Hilbert norm. -/
theorem mixedFrameNorm_eq (hp : ∀ v ≠ 0, 0 < b v v)
    (e f : Frame) (he : ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j : Idx, b (f i) (f j) = if i = j then 1 else 0)
    (J : Lin) (σ : Fin m → Bool) (T : Ten(m)) :
    mixedFrameNorm e J σ T = mixedFrameNorm f J σ T := by
  rw [mixedFrameNorm,mixedFrameNorm,complex_components,complex_components,
    frameNorm_eq hp e f he hf,frameNorm_eq hp e f he hf]

/-- Evaluation in an arbitrary orthonormal frame. -/
theorem mixedNorm_eq (hp : ∀ v ≠ 0, 0 < b v v)
    (e : Frame) (he : ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0)
    (J : Lin) (σ : Fin m → Bool) (T : Ten(m)) :
    mixedNorm b J σ T = mixedFrameNorm e J σ T := by
  have h : ∃ e : Frame, ∀ i j : Idx, b (e i) (e j) = if i = j then 1 else 0 := ⟨e,he⟩
  rw [mixedNorm,dite_eq_left h]
  exact mixedFrameNorm_eq hp _ _ h.choose_spec he J σ T

/-- Pointwise invariance of each mixed norm under a surjective
isometry preserving the complex structure. -/
theorem mixedNorm_change {a : Bilin} {T S : Ten(m)} {L J J' : Lin}
    (hs : Surjective L) (h : ∀ v w, a v w = a w v)
    (hp : ∀ v ≠ 0, 0 < a v v) (hq : ∀ v ≠ 0, 0 < b v v)
    (he : ∀ v w, a v w = b (L v) (L w))
    (hJ : ∀ v, L (J v) = J' (L v)) (hT : ∀ w, T w = S (L ∘ w))
    (σ : Fin m → Bool) : mixedNorm a J σ T = mixedNorm b J' σ S := by
  obtain ⟨e,he'⟩ := exists_metric_frame h hp
  have hi : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mpr hs
  let f := e.map (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩)
  have hf (i j : Idx) : b (f i) (f j) = if i = j then 1 else 0 :=
    (he _ _).symm.trans (he' i j)
  rw [mixedNorm_eq hp e he',mixedNorm_eq hq f hf,mixedFrameNorm,mixedFrameNorm]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
    (mixedComponent_change hJ hT σ (e ∘ i)))

end KAWA.RealChart
