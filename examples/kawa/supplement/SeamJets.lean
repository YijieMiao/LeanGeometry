module

public import JoinContinuous

/-! # Spatial derivatives of a potential after restarting at a smooth limit -/

public section
noncomputable section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


variable {T S : ℝ}

theorem smooth_add_initial [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {φ : ℝ → FunR} (f : FunR) (hg : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T) :
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ (f + φ p.2) p.1) T := by
  intro e t z ht hz
  obtain ⟨G,hG,he⟩ := hg e t z ht hz
  refine ⟨fun p ↦ (f ∘ e.val.symm) p.2 + G p,
    ((smooth_in_chart f e hz).comp (t,z) contDiffAt_snd).add hG,?_⟩
  filter_upwards [he] with p hp
  exact congrArg (f (e.val.symm p.2) + ·) hp

theorem smooth_joinAt_initial {φ : ℝ → FunR} (T : ℝ) (ψ : ℝ → FunR) (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T) :
    SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ joinAt T φ ψ p.2 p.1) T := by
  intro e t z ht hz
  obtain ⟨G,hG,he⟩ := hf e t z ht hz
  refine ⟨G,hG,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with p hp he'
  rw [joinAt_left _ _ hp.1.2]
  exact he'

theorem continuous_joinAt_jets {φ ψ : ℝ → FunR} (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T)
    (hg : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1) S)
    (hl : ∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
      TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m (φ t ∘ e.val.symm))
        (iteratedFDeriv ℝ m (ψ 0 ∘ e.val.symm)) (𝓝[<] T) K) (e : Chart n X) (j : ℕ) :
    ContinuousOn (fun p : ℝ × V ↦ iteratedFDeriv ℝ j (⇑(joinAt T φ ψ p.1) ∘ e.val.symm) p.2)
      (Ico 0 (T+S) ×ˢ e.val.target) := by
  let J := fun (u : ℝ → FunR) t ↦ iteratedFDeriv ℝ j (u t ∘ e.val.symm)
  have h := continuousOn_joinAt (T := T) (S := S) (f := J φ) (g := J ψ) e.val.open_target
    ((hf e).continuousOn_iteratedFDeriv e.val.open_target j)
    ((hg e).continuousOn_iteratedFDeriv e.val.open_target j) (hl e j)
  apply h.congr
  intro p _
  dsimp only
  rcases lt_or_ge p.1 T with ht|ht
  · rw [joinAt_left _ _ ht,joinAt_left _ _ ht]
  · rw [joinAt_right _ _ ht,joinAt_right _ _ ht]

end KAWA
