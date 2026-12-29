module

import Continuation
import Mathlib.Util.AssertNoSorry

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


example (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hw : IsKahlerRicciFlow b w T) :
    let φ := flowPotential hw.1 hw.2.2.choose Ω
    ∃ (f : FunR) (δ : ℝ) (v : ℝ → ↥(closedForms n X)),
      let a := b + T • χ + ddC n X f
      IsKahler a ∧ (∀ k, Tendsto (fun t ↦ scalarCKNorm b (φ t - f) k) (𝓝[<] T) (𝓝 0)) ∧
      (∀ (e : Chart n X) (m : ℕ) (K : Set V), IsCompact K → K ⊆ e.val.target →
        TendstoUniformlyOn (fun t ↦ iteratedFDeriv ℝ m ((w t).val e))
          (iteratedFDeriv ℝ m (a.val e)) (𝓝[<] T) K) ∧
      0 < δ ∧ IsKahlerRicciFlow a v δ ∧
      IsKahlerRicciFlow b (joinAt T w v) (T+δ) ∧
      EqOn (joinAt T w v) w (Ico 0 T) ∧ joinAt T w v T = a ∧
      ∀ s ∈ Ico 0 δ, joinAt T w v (T+s) = v s :=
  subcritical_continuation hb hT hTS hB Ω hχ hw

example (hw : IsKahlerRicciFlow b w T) (hT : 0 < T)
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
        (kahlerLog (b + t • χ + ddC n X (F t)) Ω x) (Ico 0 (T+S)) t) :=
  restart_flow hw hT Ω hχ f hp hl hj hS hv

assert_no_sorry KAWA.joinAt
#print axioms KAWA.joinAt
assert_no_sorry KAWA.joinAt_left
#print axioms KAWA.joinAt_left
assert_no_sorry KAWA.joinAt_right
#print axioms KAWA.joinAt_right
assert_no_sorry KAWA.joinAt_self
#print axioms KAWA.joinAt_self
assert_no_sorry KAWA.joinAt_derivative
#print axioms KAWA.joinAt_derivative
assert_no_sorry KAWA.continuousOn_joinAt
#print axioms KAWA.continuousOn_joinAt
assert_no_sorry KAWA.smooth_add_initial
#print axioms KAWA.smooth_add_initial
assert_no_sorry KAWA.smooth_joinAt_initial
#print axioms KAWA.smooth_joinAt_initial
assert_no_sorry KAWA.continuous_joinAt_jets
#print axioms KAWA.continuous_joinAt_jets
assert_no_sorry KAWA.joinAt_map
#print axioms KAWA.joinAt_map
assert_no_sorry KAWA.joinAt_scalar_equation
#print axioms KAWA.joinAt_scalar_equation
assert_no_sorry KAWA.restart_flow
#print axioms KAWA.restart_flow
assert_no_sorry KAWA.subcritical_continuation
#print axioms KAWA.subcritical_continuation
assert_no_sorry KAWA.continuation_of_time_gap
#print axioms KAWA.continuation_of_time_gap

end KAWA
