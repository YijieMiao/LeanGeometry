module

import MTransport
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry

/-! # Cancellation of the second chart density on a transported weighted test -/

noncomputable section
namespace KAWA.Mass
open KAWA.CT
open scoped Manifold ContDiff Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
variable (e f : Chart n X) (φ : 𝓓(⟨e.val.target, e.val.open_target⟩, ℝ))
  (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
  (A : (Fin n → ℂ) → ℝ) (hA : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ A z)

example : 𝓓(⟨f.val.target, f.val.open_target⟩, ℝ) :=
  transport e f φ h A hA

example : tsupport (transport e f φ h A hA) ⊆ (f.val ∘ e.val.symm) '' tsupport φ :=
  transport_tsupport_subset e f φ h A hA

example {x : X} (hx : x ∈ e.val.source) (hx' : x ∈ f.val.source) :
    transport e f φ h A hA (f.val x) = φ (e.val x) * A (e.val x) :=
  transport_apply e f φ h A hA hx hx'

example {x : X} (hx : x ∉ e.val.source) (hx' : x ∈ f.val.source) :
    transport e f φ h A hA (f.val x) = 0 :=
  transport_zero e f φ h A hA hx hx'

variable [T2Space X] [CompactSpace X] {p : ↥(closedForms n X)}
  (hp : IsKahler p) (l m : (Fin n → ℂ) →ₗ[ℝ] ℝ) (v w : Fin n → ℂ)

include h hp in
example : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ (fun y =>
    ((modelFactor n * (metricMatrix p f (f.val (e.val.symm y))).det.re) *
      (modelFactor n * (metricMatrix p e y).det.re)⁻¹) *
    (l (fderiv ℂ (f.val ∘ e.val.symm) y v) * m (fderiv ℂ (f.val ∘ e.val.symm) y w))) z :=
  transport_factor_smooth hp e f φ h l m v w

example {x : X} (hx : x ∈ e.val.source) (hx' : x ∈ f.val.source) :
    normalize hp f (transport e f φ h _ (transport_factor_smooth hp e f φ h l m v w))
      (f.val x) = normalize hp e φ (e.val x) *
        (l (fderiv ℂ (f.val ∘ e.val.symm) (e.val x) v) *
         m (fderiv ℂ (f.val ∘ e.val.symm) (e.val x) w)) := by
  rw [normalize_apply, transport_apply e f φ h _ _ hx hx', normalize_apply, e.val.left_inv hx]
  have hc := mul_inv_cancel₀ (mul_pos (modelFactor_pos n)
    (metricMatrix_det_pos hp f (f.val.map_source hx'))).ne'
  conv_rhs => rw [← one_mul (_ * _), ← hc]
  ring

assert_no_sorry transport
assert_no_sorry transport_tsupport_subset
assert_no_sorry transport_apply
assert_no_sorry transport_zero
assert_no_sorry transport_factor_smooth

end KAWA.Mass
