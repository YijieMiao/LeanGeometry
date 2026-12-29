module

import EBarrierPoles
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EBarrierPoles -/

noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {u : X → WithBot ℝ} {c : ℝ}
variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms m Y)}
local notation "P" => (Fin m → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    [PreconnectedSpace Y] (hb : IsKahler b) (f : F) {y : Y}
    (hi : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    (hz : topPowerIntegral hb (holomorphicPull f α) = 0) :
    range f ⊆ {x | u x = ⊥} :=
  image_poles_of_top_zero hp ha hu hf hc hl hb f hi hz

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    [PreconnectedSpace Y] (hb : IsKahler b) {V : Set X} {D : Set Y} {r : X → Y}
    {f : F} (h : OverRegular V f D r) (hz : regularIntegral m V α = 0) :
    V ⊆ {x | u x = ⊥} :=
  poles_of_regular_zero hp ha hu hf hc hl hb h hz

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    (hr : HasModifications n X) : integralNull α ⊆ {x | u x = ⊥} :=
  integralNull_subset_poles hp ha hu hf hc hl hr

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    (hr : HasModifications n X) (hf₀ : ∀ x, u x ≠ ⊥) :
    integralNull α = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hf₀ x (integralNull_subset_poles hp ha hu hf hc hl hr hx)

assert_no_sorry KAWA.CT.image_poles_of_top_zero
#print axioms KAWA.CT.image_poles_of_top_zero
assert_no_sorry KAWA.CT.poles_of_regular_zero
#print axioms KAWA.CT.poles_of_regular_zero
assert_no_sorry KAWA.CT.integralNull_subset_poles
#print axioms KAWA.CT.integralNull_subset_poles

end KAWA.CT
