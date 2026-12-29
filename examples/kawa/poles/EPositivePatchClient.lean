module

import EPositivePatch
import Mathlib.Util.AssertNoSorry

/-! # Public tests for EPositivePatch -/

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

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms m Y)}
local notation "P" => (Fin m → ℂ)
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

example (hp : IsKahler p) (hb : IsKahler b) (f : F) {y : Y}
    (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) {U : Set X} (ho : IsOpen U)
    (hU : f y ∈ U) {D : ℝ} (hD : 0 < D)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ w : ↥(closedForms n X), IsKahler w ∧
      classOf n X w = classOf n X (α + δ • p) ∧
      ∀ (i : Chart n X) z, z ∈ i.val.target → i.val.symm z ∈ U →
        D • metricMatrix p i z ≤ metricMatrix w i z) :
    0 < topPowerIntegral hb (holomorphicPull f α) :=
  positive_of_patch hp hb f h ho hU hD ha

assert_no_sorry KAWA.CT.positive_of_patch
#print axioms KAWA.CT.positive_of_patch

end KAWA.CT
