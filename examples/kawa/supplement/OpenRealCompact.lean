module

public import OpenReal
public import OpenSubset
public import IntrinsicOrderOverlap

/-!
# Compact-uniform real bounds on the flow domain

KAWA Theorem 3.11, p. 23. The sum includes both real tensor conventions.
The equality between charts works at every order. The quantitative flow
application below controls order zero and order one.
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

/-- Real pointwise sum through order k in the preferred chart. -/
@[expose] def intrinsicSize (b g : ↥(closedForms n X)) (k : ℕ) (x : X) : ℝ :=
  realJetSize b g ⟨chartAt V x,chart_mem_atlas _ _⟩ k (chartAt V x x)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]

theorem intrinsicSize_eq (hb : IsKahler b) (g : ↥(closedForms n X)) (k : ℕ)
    (e : Chart n X) {x : X} (he : x ∈ e.val.source) :
    intrinsicSize b g k x = realJetSize b g e k (e.val x) := by
  let a : Chart n X := ⟨chartAt V x,chart_mem_atlas _ _⟩
  have ha : x ∈ a.val.source := mem_chart_source _ _
  change realJetSize b g a k (a.val x) = _
  unfold realJetSize
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (chartForm_covariantJet_change b isOpen_univ (fun i z hz _ ↦ hb i z hz)
      g a e (mem_univ x) ha he j).2
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (chartMetric_covariantJet_change b isOpen_univ (fun i z hz _ ↦ hb i z hz)
      g a e (mem_univ x) ha he j).2

theorem intrinsic_first_bound [SigmaCompactSpace X] (hb : IsKahler b)
    {K : Set X} (hk : IsCompact K)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        intrinsicSize b (w t) 1 x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize b (w t) 1 x ≤ C ε) := by
  classical
  obtain ⟨s,e,L,hL,hcov⟩ := exists_compact_chart_cover n X hk
  choose C hC using fun i ↦ real_first_bound_on_chart hb isOpen_univ (e i)
    (hL i).1 (hL i).2 (fun _ _ ↦ mem_univ _) hN
  refine ⟨fun ε ↦ ∑ i ∈ s, |C i ε|,?_⟩
  intro a ha
  choose M hM using fun i ↦ hC i a ha
  refine ⟨∑ i ∈ s, |M i|,?_⟩
  intro τ w hw hc t ht ht' x hx
  obtain ⟨i,hi,he,hz⟩ := hcov x hx
  obtain ⟨h₀,hε⟩ := hM i τ w hw (fun r hr hr' j z hj _ ↦ hc r hr hr' j z hj)
    t ht ht' _ (interior_subset hz)
  rw [intrinsicSize_eq hb _ _ _ he]
  have hsum (f : X → ℝ) : f i ≤ ∑ j ∈ s, |f j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |f j|) (fun _ _ ↦ abs_nonneg _) hi)
  exact ⟨h₀.trans (hsum M),fun ε hp h ↦ (hε ε hp h).trans (hsum fun j ↦ C j ε)⟩

variable [CompactSpace X] (U : Opens X) [Nonempty U]

theorem intrinsic_first_bound_on_open (hb : KAWA.IsKahler b) {K : Set X}
    (hk : IsCompact K) (hku : K ⊆ U) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n U), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n U)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n U) z, z ∈ e.val.target →
        ∀ v : V,
          N⁻¹ * (restrictForm U b).val e z ![v,I • v] ≤ (w t).val e z ![v,I • v] ∧
          (w t).val e z ![v,I • v] ≤ N * (restrictForm U b).val e z ![v,I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x : U, x.val ∈ K →
        intrinsicSize (restrictForm U b) (w t) 1 x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → intrinsicSize (restrictForm U b) (w t) 1 x ≤ C ε) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace V U
  let L : Set U := Subtype.val ⁻¹' K
  have hL : IsCompact L := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have he : (Subtype.val : U → X) '' L = K :=
      Set.Subset.antisymm (image_preimage_subset _ _) (fun x hx ↦ ⟨⟨x,hku hx⟩,hx,rfl⟩)
    exact he.symm ▸ hk
  obtain ⟨C,hC⟩ := intrinsic_first_bound
    (restrictForm_positive U hb) hL hN
  refine ⟨C,?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := hC a ha
  refine ⟨M,?_⟩
  intro τ w hw hc t ht ht' x hx
  exact hM τ w hw hc t ht ht' x hx

end KAWA.OpenDomain
