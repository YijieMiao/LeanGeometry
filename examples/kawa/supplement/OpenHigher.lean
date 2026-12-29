module

public import RealHigher
public import MetricTime

/-!
# Local estimates of every intrinsic order

Tosatti, KAWA, Theorem 3.11, p. 23. All derivatives here are real
covariant derivatives with respect to the fixed background. The last
theorem takes solutions defined only on the open subset.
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

theorem intrinsic_higher_bound [SigmaCompactSpace X] (k : ℕ) (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) k x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) k x ≤ C ε) := by
  apply intrinsic_higher_of_positive_coordinates k hb hu hk hku hN
  intro _ m hm L e o r R _ hr hs hin
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact chart_spatial_jets_of_comparison k hb hu e L o hr hs hin hN

variable [CompactSpace X] (U : Opens X) [Nonempty U]

theorem intrinsic_higher_bound_on_open (k : ℕ) (hb : KAWA.IsKahler b) {K : Set X}
    (hk : IsCompact K) (hku : K ⊆ U) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n U), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n U)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n U) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * (restrictForm U b).val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * (restrictForm U b).val e z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x : U, x.val ∈ K →
        intrinsicSize (restrictForm U b) (w t) k x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize (restrictForm U b) (w t) k x ≤ C ε) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace V U
  let L : Set U := Subtype.val ⁻¹' K
  have hL : IsCompact L := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have he : (Subtype.val : U → X) '' L = K :=
      Set.Subset.antisymm (image_preimage_subset _ _) (fun x hx ↦ ⟨⟨x,hku hx⟩,hx,rfl⟩)
    exact he.symm ▸ hk
  obtain ⟨C,hC⟩ := intrinsic_higher_bound k
    (restrictForm_positive U hb) isOpen_univ hL (subset_univ _) hN
  refine ⟨C,?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := hC a ha
  refine ⟨M,?_⟩
  intro τ w hw hc t ht ht' x hx
  exact hM τ w hw (fun t ht hτ e z hz _ ↦ hc t ht hτ e z hz) t ht ht' x hx

end KAWA.OpenDomain
