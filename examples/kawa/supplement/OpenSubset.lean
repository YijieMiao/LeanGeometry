module

public import OpenFirst
import all LeanGeometry.Geometry.Kahler.ComponentPotential

/-!
# First derivative bound on the flow domain itself

KAWA Theorem 3.11, p. 23, first order in the fixed Hermitian norm.
The flow and its initial data are defined on the nonempty open subset.
Restriction uses the atlas construction of ComponentPotential.
-/

public section
namespace KAWA.OpenDomain
open Matrix Complex Set Filter TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

theorem isKahler_iff (a : ↥(closedForms n X)) :
    IsKahler a ↔ KAWA.IsKahler a := Iff.rfl

theorem flow_iff (a : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)) (τ : ℝ≥0∞) :
    IsKahlerRicciFlowOn a w τ ↔ KAWA.IsKahlerRicciFlowOn a w τ := Iff.rfl

variable (U : Opens X) [Nonempty U]

/-- Restrict a real closed (1,1)-form to the open submanifold. -/
noncomputable def restrictForm (a : ↥(closedForms n X)) : ↥(closedForms n U) :=
  ⟨_, restrictedClosed a⟩

theorem restrictForm_positive (hb : KAWA.IsKahler b) : IsKahler (restrictForm U b) := by
  intro e z hz v hv
  change 0 < restrictedData b.val e z _
  rw [(restrictedData_eq b.val e hz).eq_of_nhds]
  exact hb _ _ (ambientChart_target e hz) v hv

/-- Both constants in the first order bound for the actual open subset.
No solution on the complement, even at time zero, is required. -/
theorem first_bound_on_open (hb : KAWA.IsKahler b) {K : Set X}
    (hk : IsCompact K) (hku : K ⊆ U) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n U), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n U)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n U) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * (restrictForm U b).val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * (restrictForm U b).val e z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x : U, x.val ∈ K →
        backgroundFirstNorm (restrictForm U b) (w t) x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → backgroundFirstNorm (restrictForm U b) (w t) x ≤ C ε) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace V U
  let L : Set U := Subtype.val ⁻¹' K
  have hL : IsCompact L := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have he : (Subtype.val : U → X) '' L = K :=
      Set.Subset.antisymm (image_preimage_subset _ _) (fun x hx ↦ ⟨⟨x,hku hx⟩,hx,rfl⟩)
    exact he.symm ▸ hk
  obtain ⟨C,hC⟩ := backgroundFirstNorm_bound_of_comparison
    (restrictForm_positive U hb) isOpen_univ hL (subset_univ L) hN
  refine ⟨C,?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := hC a ha
  refine ⟨M,?_⟩
  intro τ w hw hc t ht ht' x hx
  exact hM τ w hw (fun s hs hs' e z hz _ ↦ hc s hs hs' e z hz) t ht ht' x hx

end KAWA.OpenDomain
