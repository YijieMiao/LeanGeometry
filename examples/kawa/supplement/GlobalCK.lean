module

public import LocalEstimates

/-!
# Application of the local estimates to (3.29)

Take the initial form itself as the fixed reference on the entire
compact manifold. Both the comparison and the flow use the original
geometric definitions.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Set Filter Complex RealChart TopologicalSpace
open scoped Manifold ContDiff ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

variable [CompactSpace X]

/-- KAWA (3.29) under the two-sided comparison (3.25). -/
theorem global_form_bounds (hb : KAWA.IsKahler b) {N : ℝ} (hN : 0 < N) (k : ℕ) :
    ∃ C : ℝ, ∀ (T : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), KAWA.IsKahlerRicciFlowOn b w T →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * b.val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → formCKNorm b (w t) k univ ≤ C := by
  have hp := (isKahler_iff b).mpr hb
  obtain ⟨_,h⟩ := local_form_bounds k hp isOpen_univ isCompact_univ (subset_univ _) hN
  obtain ⟨A,hA⟩ := h b hp
  refine ⟨A,?_⟩
  intro T w hw hc t ht ht'
  exact (hA T w ((flow_iff _ _ _).mpr hw) (fun s h₁ h₂ e z hz _ ↦ hc s h₁ h₂ e z hz)
    t ht ht').1

end KAWA.OpenDomain
