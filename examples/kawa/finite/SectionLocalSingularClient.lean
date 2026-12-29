module

import SectionLocalSingular
import Mathlib.Util.AssertNoSorry

/-! # Public applications of smooth convergence off the poles of a barrier -/

noncomputable section
namespace KAWA
open Set Complex Filter TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)

assert_no_sorry singular_metric_limit
#print axioms singular_metric_limit
assert_no_sorry singularitySet_subset_poles
#print axioms singularitySet_subset_poles

variable {χ : ↥(closedForms n X)} {ε : ℝ} {u : X → ℝ}
    (hT : 0 < T) (hb : IsKahler b)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix b e z ≤ metricMatrix (b + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (hw : IsKahlerRicciFlow b w T)

include hT hb hχ hu hn h1 hreg hε hbar hw in
example (U : Opens X) [Nonempty U] (hU : ∀ x ∈ U, 0 < u x) :
    ∃ g : ↥(closedForms n U), OpenDomain.IsKahler g ∧
      (∀ (e : Chart n U) (j : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ j ((OpenDomain.restrictForm U (w t)).val e))
          (iteratedFDeriv ℝ j (g.val e)) (𝓝[<] T) K) ∧
      ∀ x ∈ U, x ∉ singularitySet w T :=
  singular_metric_limit hT hb Ω hχ hu hn h1 hreg hε hbar hw U hU

include hT hb hχ hu hn h1 hreg hε hbar hw in
example : singularitySet w T ⊆ {z : X | u z = 0} :=
  singularitySet_subset_poles hT hb Ω hχ hu hn h1 hreg hε hbar hw

end KAWA
