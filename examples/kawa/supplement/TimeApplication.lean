module

public import MaximalTime
public import MixedTimeBounds

/-! # Simultaneous application of (3.29), (3.12), (3.13), (3.14) and (3.1) -/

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


theorem metric_and_potential_estimates (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ (C D : ℕ → ℝ) (A : ℕ → ℕ → ℝ), (∀ k, 0 < C k) ∧ (∀ k, 0 < D k) ∧
      (∀ k j, 0 < A k j) ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
        let φ := flowPotential hw.1 hw.2.2.choose Ω
        ∃ ψ : ℕ → ℝ → FunR, ∀ t ∈ Ico 0 T,
          (∀ k, OpenDomain.formCKNorm b (w t) k univ ≤ D k) ∧
          (∀ k, scalarCKNorm b (φ t) k ≤ C k) ∧
          (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
            (C 0)⁻¹ * b.val e z ![v,Complex.I • v] ≤ (w t).val e z ![v,Complex.I • v]) ∧
          (∀ j, (∀ x, ψ j t x = iteratedDerivWithin j (fun s ↦ φ s x) (Ico 0 T) t) ∧
            ∀ k, scalarCKNorm b (ψ j t) k ≤ A k j) := by
  obtain ⟨_,N,_,hN,hc⟩ := flow_trace_and_metric_bounds hT hTS hB Ω hχ hb
  choose D hD using OpenDomain.global_form_bounds hb hN
  obtain ⟨C,hC,hφ,_⟩ := subcritical_estimates hb hT hTS hB Ω hχ
  obtain ⟨A,hA,hψ⟩ := subcritical_mixed_bounds hb hT hTS hB Ω hχ
  refine ⟨C,fun k ↦ max 1 (D k),A,hC,fun _ ↦ zero_lt_one.trans_le (le_max_left ..),hA,?_⟩
  intro w hw φ
  obtain ⟨ψ,hj⟩ := hψ w hw
  refine ⟨ψ,?_⟩
  intro t ht
  refine ⟨?_,(hφ w hw t ht).1,(hφ w hw t ht).2,fun j ↦ hj j t ht⟩
  intro k
  have h := (isKahlerRicciFlowOn_ofReal_iff hT).mpr hw
  have hlt : ENNReal.ofReal t < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2
  exact (hD k _ w h (fun s hs hs' ↦ (hc w hw s
    ⟨hs,(ENNReal.ofReal_lt_ofReal_iff hT).mp hs'⟩).2) t ht.1 hlt).trans
      (le_max_right ..)

/-- The immortal case of (3.1) is independent of the initial Kähler metric. -/
theorem immortal_independent (hb : IsKahler b) {a : ↥(closedForms n X)} (ha : IsKahler a) :
    (∃ w, IsKahlerRicciFlowOn b w ⊤) ↔ ∃ v, IsKahlerRicciFlowOn a v ⊤ := by
  rw [immortal_iff_nef hb,immortal_iff_nef ha,firstChernClass_eq hb ha]

end KAWA
