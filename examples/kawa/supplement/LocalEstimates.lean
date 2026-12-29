module

public import MixedCKNorm

/-!
# Local estimates for Kähler–Ricci flow

Valentino Tosatti, KAWA lecture notes, arXiv:1508.04823v5, Theorem 3.11
and (3.27)–(3.28), p. 23. The form and flow live on the open submanifold.
The comparison metric is restricted from the ambient compact manifold.
The Cᵏ norm uses the mixed covariant derivatives of §2.3, p. 8.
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

/-- Every intrinsic order on compact subsets of the comparison domain.
This includes the whole-manifold application (3.29) with b = w₀. -/
theorem local_form_bounds [SigmaCompactSpace X] (k : ℕ) (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v,I • v] ≤ (w t).val j z ![v,I • v] ∧
          (w t).val j z ![v,I • v] ≤ N * b.val j z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
        formCKNorm b (w t) k K ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → formCKNorm b (w t) k K ≤ C ε) := by
  obtain ⟨C,h⟩ := intrinsic_higher_bound k hb hu hk hku hN
  refine ⟨fun ε ↦ ∑ _i ∈ mixedOrders k, |C ε|,?_⟩
  intro w₀ hp
  obtain ⟨A,hA⟩ := h w₀ hp
  refine ⟨∑ _i ∈ mixedOrders k, |A|,?_⟩
  intro τ w hw hc t ht ht'
  have h₀ := hA τ w hw hc t ht ht'
  exact ⟨formCKNorm_le hb _ (fun x hx ↦ (h₀ x hx).1),
    fun ε hε hh ↦ formCKNorm_le hb _ (fun x hx ↦ (h₀ x hx).2 ε hε hh)⟩

variable [CompactSpace X] (U : Opens X) [Nonempty U]

/-- Theorem 3.11. The delayed constant is chosen before even the initial
metric. Both constants are fixed before the lifespan and solution. -/
theorem local_derivative_estimates (hb : KAWA.IsKahler b) {K : Set X} (hk : IsCompact K) (hi : K ⊆ U)
    {k : ℕ} (_hk' : 1 ≤ k) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n U), IsKahler w₀ → ∃ A : ℝ,
      ∀ T : ℝ≥0∞, 0 < T → ∀ w : ℝ → ↥(closedForms n U),
      IsKahlerRicciFlowOn w₀ w T →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ∀ (e : Chart n U) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * (restrictForm U b).val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * (restrictForm U b).val e z ![v,I • v]) →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T →
        formCKNorm (restrictForm U b) (w t) k (Subtype.val ⁻¹' K) ≤ A) ∧
      (∀ ε : ℝ, 0 < ε → ENNReal.ofReal ε < T → ∀ t : ℝ, ε ≤ t → ENNReal.ofReal t < T →
        formCKNorm (restrictForm U b) (w t) k (Subtype.val ⁻¹' K) ≤ C ε) := by
  obtain ⟨C,h⟩ := intrinsic_higher_bound_on_open U k hb hk hi hN
  refine ⟨fun ε ↦ ∑ _i ∈ mixedOrders k, |C ε|,?_⟩
  intro w₀ hp
  obtain ⟨A,hA⟩ := h w₀ hp
  refine ⟨∑ _i ∈ mixedOrders k, |A|,?_⟩
  intro T _ w hw hc
  have h₀ := hA T w hw hc
  have hpos := restrictForm_positive U hb
  constructor
  · intro t ht ht'
    exact formCKNorm_le hpos _ (fun x hx ↦ (h₀ t ht ht' x hx).1)
  · intro ε hε _ t hεt ht'
    exact formCKNorm_le hpos _
      (fun x hx ↦ (h₀ t (hε.le.trans hεt) ht' x hx).2 ε hε hεt)

end KAWA.OpenDomain
