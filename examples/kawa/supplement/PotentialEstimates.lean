module

public import PotentialBounds
public import FlowApplication

/-!
# Tosatti, KAWA Theorem 3.6, equations (3.12) and (3.13)

First fix a background on a strictly longer interval. One sequence of constants
controls every solution of either equation, including the metric bound with C₀.
In the maximal time argument all choices, including the normalisation of the
volume form, are made from the initial metric before quantifying over solutions.
-/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem subcritical_estimates (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      (∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T), ∀ t ∈ Ico 0 T,
        (∀ k, scalarCKNorm b (flowPotential hw.1 hw.2.2.choose Ω t) k ≤ C k) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
          (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v]) ∧
      ∀ φ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
        (∀ t ∈ Ico 0 T, IsKahler (b + t • χ + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (b + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
        ∀ t ∈ Ico 0 T, (∀ k, scalarCKNorm b (φ t) k ≤ C k) ∧
          ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
            (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤
              (b + t • χ + ddC n X (φ t)).val e z ![v,Complex.I • v] := by
  obtain ⟨_,N,_,hN,hc⟩ := flow_trace_and_metric_bounds hT hTS hB Ω hχ hb
  choose D hD using subcritical_potential_norm hb hT hTS hB Ω hχ
  let C := fun k ↦ max N (D k)
  have h (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T)
      (t : ℝ) (ht : t ∈ Ico 0 T) :
        (∀ k, scalarCKNorm b (flowPotential hw.1 hw.2.2.choose Ω t) k ≤ C k) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
          (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v] := by
    refine ⟨fun k ↦ (hD k w hw t ht).trans (le_max_right _ _),?_⟩
    intro e z hz v
    have hv : 0 ≤ b.val e z ![v,Complex.I • v] := by
      by_cases hv : v = 0
      · rw [hv,metricMatrix_eval b e hz]
        simp
      exact (hb e z hz v hv).le
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hN (le_max_left N (D 0))) hv).trans
      ((hc w hw t ht).2 e z hz v).1
  refine ⟨C,fun k ↦ hN.trans_le (le_max_left ..),h,?_⟩
  intro φ hf hi he t ht
  have hw := scalar_solution_is_flow hT Ω hχ hf hi he
  have heq := flowPotential_eq_of_deriv hw.1 hw.2.2.choose Ω hi
    (fun s hs ↦ (he s hs).2) ht
  refine ⟨?_,(h _ hw t ht).2⟩
  rw [heq]
  exact (h _ hw t ht).1

/-- The choices and Cₖ in the contradiction setup on p. 16 depend on b alone. -/
theorem potential_estimates_of_time_gap (hb : IsKahler b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) :
    let T := (flowTime b).toReal
    0 < T ∧ ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (C : ℕ → ℝ),
      T < S ∧ ENNReal.ofReal S < classTime n X b (firstChernClass b hb) ∧
      (∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) ∧ ricciVolume Ω = -χ ∧
      (∀ k, 0 < C k) ∧
      (∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T), ∀ t ∈ Ico 0 T,
        (∀ k, scalarCKNorm b (flowPotential hw.1 hw.2.2.choose Ω t) k ≤ C k) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
          (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v]) ∧
      ∀ φ : ℝ → FunR,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T → φ 0 = 0 →
        (∀ t ∈ Ico 0 T, IsKahler (b + t • χ + ddC n X (φ t)) ∧
          ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (b + t • χ + ddC n X (φ t)) Ω x) (Ico 0 T) t) →
        ∀ t ∈ Ico 0 T, (∀ k, scalarCKNorm b (φ t) k ≤ C k) ∧
          ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
            (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤
              (b + t • χ + ddC n X (φ t)).val e z ![v,Complex.I • v] := by
  obtain ⟨ht,S,χ,Ω,hs,hS,hB,hχ⟩ := initial_background hb (positive_flow_time hb) hgap
  obtain ⟨C,h⟩ := subcritical_estimates hb ht hs hB Ω hχ
  exact ⟨ht,S,χ,Ω,C,hs,hS,hB,hχ,h⟩

end KAWA
