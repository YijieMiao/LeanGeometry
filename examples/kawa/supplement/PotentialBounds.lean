module

public import LogBounds
public import PotentialIntegral
public import ScalarNormBasic
public import LeanGeometry.KahlerRicciFlow.ScalarApplication

/-! # KAWA (3.12) in every chart and the global scalar norm -/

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


theorem subcritical_potential_chart (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ)
    (e : Chart n X) {K : Set V} (hk : IsCompact K) (hs : K ⊆ e.val.target) (j : ℕ) :
    ∃ C : ℝ, ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      ∀ t ∈ Ico 0 T, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm) z‖ ≤ C := by
  obtain ⟨_,N,_,hN,hc⟩ := flow_trace_and_metric_bounds hT hTS hB Ω hχ hb
  obtain ⟨A,hA⟩ := log_coordinate_bound_of_comparison hb hT hN Ω e hk hs j
  refine ⟨|A| * T,?_⟩
  intro w hw t ht z hz
  have h := hA w hw (fun s hx ↦ (hc w hw s hx).2)
  exact flowPotential_spatial_bound hw Ω e (hs hz) j (fun s hx ↦ h s hx z hz) ht

theorem subcritical_potential_norm (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (k : ℕ) :
    ∃ C : ℝ, ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      ∀ t ∈ Ico 0 T, scalarCKNorm b (flowPotential hw.1 hw.2.2.choose Ω t) k ≤ C := by
  let P := fun f : FunR ↦
    ∃ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      ∃ t ∈ Ico 0 T, f = flowPotential hw.1 hw.2.2.choose Ω t
  have hP : ∀ (e : Chart n X) {K : Set V}, IsCompact K → K ⊆ e.val.target →
      ∀ j : ℕ, ∃ C : ℝ, ∀ f : FunR, P f → ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (f ∘ e.val.symm) z‖ ≤ C := by
    intro e K hk hs j
    obtain ⟨C,hC⟩ := subcritical_potential_chart hb hT hTS hB Ω hχ e hk hs j
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,t,ht,rfl⟩
    exact hC w hw t ht
  obtain ⟨C,hC⟩ := scalarCKNorm_bound hb k P hP
  exact ⟨C,fun w hw t ht ↦ hC _ ⟨w,hw,t,ht,rfl⟩⟩

end KAWA
