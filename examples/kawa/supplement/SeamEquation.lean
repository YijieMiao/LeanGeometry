module

public import SeamJets
public import EndMetricLog
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The scalar evolution through the restarting time

The same volume form and affine direction work on the two time intervals.
The normalised potential of the restarted flow must be translated by the
terminal potential. The spatial Hessian limit identifies the left time derivative.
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


theorem joinAt_map {Y Z : Type*} (T : ℝ) (f g : ℝ → Y) (a : Y → Z) (t : ℝ) :
    joinAt T (fun s ↦ a (f s)) (fun s ↦ a (g s)) t = a (joinAt T f g t) := by
  unfold joinAt
  split <;> rfl

theorem joinAt_scalar_equation (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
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
    F 0 = 0 ∧
    (∀ t ∈ Ico 0 (T+S), joinAt T w v t = b + t • χ + ddC n X (F t)) ∧
    (∀ t ∈ Ico 0 (T+S), IsKahler (b + t • χ + ddC n X (F t)) ∧
      ∀ x : X, HasDerivWithinAt (fun s ↦ F s x)
        (kahlerLog (b + t • χ + ddC n X (F t)) Ω x) (Ico 0 (T+S)) t) := by
  intro φ ψ F
  have hi : ψ 0 = f := by
    unfold ψ
    rw [flowPotential_zero _ _ Ω hS,add_zero]
  have hr (t : ℝ) (ht : t ∈ Ico 0 (T+S)) (hg : T ≤ t) : t-T ∈ Ico 0 S :=
    ⟨sub_nonneg.mpr hg,by linarith only [ht.2]⟩
  have hform (t : ℝ) (ht : t ∈ Ico 0 (T+S)) :
      joinAt T w v t = b + t • χ + ddC n X (F t) := by
    unfold F
    rcases lt_or_ge t T with h|h
    · rw [joinAt_left w v h,joinAt_left φ ψ h]
      exact hw.potential_form Ω hχ ⟨ht.1,h⟩
    rw [joinAt_right w v h,joinAt_right φ ψ h,hv.potential_form Ω hχ (hr t ht h)]
    unfold ψ
    rw [map_add,sub_smul]
    abel
  refine ⟨?_,hform,?_⟩
  · unfold F
    rw [joinAt_left φ ψ hT]
    exact flowPotential_zero _ _ Ω hT
  intro t ht
  rw [← hform t ht]
  constructor
  · rcases lt_or_ge t T with h|h
    · rw [joinAt_left w v h]
      exact hw.2.2.choose t ⟨ht.1,h⟩
    rw [joinAt_right w v h]
    exact hv.2.2.choose _ (hr t ht h)
  intro x
  have hleft : Tendsto (fun s ↦ φ s x) (𝓝[<] T) (𝓝 (ψ 0 x)) := by
    rw [hi]
    exact hl.tendsto_at x
  have ha : Tendsto (fun t ↦ kahlerLog (w t) Ω x) (𝓝[<] T) (𝓝 (kahlerLog (v 0) Ω x)) := by
    rw [hv.2.1]
    exact terminal_kahlerLog_limit hw hT Ω hχ f
      (fun e z hz ↦ (hj e 2 {z} isCompact_singleton
        (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)) hp x
  have hg (s : ℝ) (hs : s ∈ Ico 0 S) :
      HasDerivWithinAt (fun r ↦ ψ r x) (kahlerLog (v s) Ω x) (Ico 0 S) s :=
    (flowPotential_deriv hv.1 hv.2.2.choose Ω hs x).const_add (f x)
  have hd := joinAt_derivative hT (fun s ↦ φ s x) (fun s ↦ ψ s x)
    (fun s ↦ kahlerLog (w s) Ω x) (fun s ↦ kahlerLog (v s) Ω x)
    (fun s hs ↦ flowPotential_deriv hw.1 hw.2.2.choose Ω hs x) hg hleft ha ht
  rw [joinAt_map T w v (fun a ↦ kahlerLog a Ω x) t] at hd
  have hej : joinAt T (fun s ↦ φ s x) (fun s ↦ ψ s x) = fun s ↦ F s x :=
    funext (joinAt_map T φ ψ (fun a ↦ a x))
  rw [hej] at hd
  exact hd

end KAWA
