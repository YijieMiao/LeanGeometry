module

public import SeamEquation
public import SeamSmooth
public import LeanGeometry.KahlerRicciFlow.ScalarApplication
public import LeanGeometry.KahlerRicciFlow.FlowInterval

/-!
# Smooth continuation of the Kähler–Ricci flow

The jets and the scalar equation imply joint smoothness across T by
differentiating the evolution. No matching of time derivatives is assumed.
The joined solution is the original one on the entire first interval
and exactly the restarted solution on the second interval.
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


theorem restart_flow (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (f : FunR)
    (hp : IsKahler (b + T • χ + ddC n X f))
    (hl : TendstoUniformly (fun t ↦ ⇑(flowPotential hw.1 hw.2.2.choose Ω t)) (⇑f) (𝓝[<] T))
    (hj : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (flowPotential hw.1 hw.2.2.choose Ω t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (f ∘ e.val.symm)) (𝓝[<] T) K)
    {v : ℝ → ↥(closedForms n X)} {S : ℝ} (hS : 0 < S)
    (hv : IsKahlerRicciFlow (b + T • χ + ddC n X f) v S) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    let ψ := fun t ↦ f + flowPotential hv.1 hv.2.2.choose Ω t
    let F := joinAt T φ ψ
    IsKahlerRicciFlow b (joinAt T w v) (T+S) ∧
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ F p.2 p.1) (T+S) ∧
    F 0 = 0 ∧
    (∀ t ∈ Ico 0 (T+S), joinAt T w v t = b + t • χ + ddC n X (F t)) ∧
    (∀ t ∈ Ico 0 (T+S), IsKahler (b + t • χ + ddC n X (F t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ F s x)
        (kahlerLog (b + t • χ + ddC n X (F t)) Ω x) (Ico 0 (T+S)) t) := by
  intro φ ψ F
  obtain ⟨hi,hm,he⟩ := joinAt_scalar_equation hw hT Ω hχ f hp hl hj hS hv
  have hg : ψ 0 = f := by
    unfold ψ
    rw [flowPotential_zero _ _ Ω hS,add_zero]
  have hf := flowPotential_smooth hw.1 hw.2.2.choose Ω
  have hc := continuous_joinAt_jets (φ := φ) (ψ := ψ) hf
    (smooth_add_initial f (flowPotential_smooth hv.1 hv.2.2.choose Ω))
    (fun e m K hk hs ↦ by
      rw [hg]
      exact hj e m K hk hs)
  have hF := smooth_of_spatial_evolution (φ := F) hT Ω
    (smooth_joinAt_initial (φ := φ) T ψ hf) hc he
  have h := add_pos hT hS
  exact ⟨flow_congr h (scalar_solution_is_flow (φ := F) h Ω hχ hF hi he)
    (fun _ ht ↦ hm _ ht),hF,hi,hm,he⟩

end KAWA
