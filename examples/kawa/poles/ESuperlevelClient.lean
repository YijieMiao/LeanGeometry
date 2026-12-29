module

import ESuperlevel
import Mathlib.Util.AssertNoSorry

/-! # Public tests for ESuperlevel -/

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

example (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hu : UpperSemicontinuous u)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    (a : ℝ) (δ : ℝ) (hd : 0 < δ) :
    ∃ w : ↥(closedForms n X), IsKahler w ∧ classOf n X w = classOf n X (α + δ • p) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → (a : WithBot ℝ) ≤ u (e.val.symm z) →
        c • metricMatrix p e z ≤ metricMatrix w e z :=
  strict_superlevel hp ha hu hf hc hl a δ hd

assert_no_sorry KAWA.CT.strict_superlevel
#print axioms KAWA.CT.strict_superlevel

end KAWA.CT
