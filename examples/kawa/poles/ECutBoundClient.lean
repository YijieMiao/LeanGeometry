module

import ECutBound
import Mathlib.Util.AssertNoSorry

/-! # Public tests for ECutBound -/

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

example (hp : IsKahler p)
    (hf : ∀ x, u x ≠ ⊥ → ContinuousAt u x ∧
      ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (u y).unbotD 0) x)
    (hc : 0 < c)
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target → u (e.val.symm z) ≠ ⊥ →
      c • metricMatrix p e z ≤ metricMatrix α e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (u y).unbotD 0) ∘ e.val.symm)) z))
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ deriv χ x)
    (ho : ∀ x, deriv χ x ≤ 1) (hd : ∀ x, 0 ≤ deriv (deriv χ) x)
    {v g : FunR} {δ C : ℝ} (hδ : 0 < δ) (hv : IsKahler (α + ddC n X v + δ • p))
    (hg₀ : ∀ x, u x = ⊥ → ∀ᶠ y in 𝓝 x, g y = 0)
    (hg : ∀ x, u x ≠ ⊥ → ∀ᶠ y in 𝓝 x, g y = χ ((u y).unbotD 0 - v y + C))
    (e : Chart n X) (z : Q) (hz : z ∈ e.val.target) :
    let w := α + ddC n X v + δ • p + ddC n X g
    0 ≤ metricMatrix w e z ∧ (u (e.val.symm z) ≠ ⊥ →
      deriv χ ((u (e.val.symm z)).unbotD 0 - v (e.val.symm z) + C) = 1 →
      c • metricMatrix p e z ≤ metricMatrix w e z) :=
  cut_bound hp hf hc hl hs hn ho hd hδ hv hg₀ hg e z hz

assert_no_sorry KAWA.CT.cut_bound
#print axioms KAWA.CT.cut_bound

end KAWA.CT
