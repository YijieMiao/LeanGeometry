module

public import CompactNorm
public import SmoothTimeDerivative
public import RestrictTime
public import Continuation

/-!
# KAWA §3.4, the mixed bounds after (3.13)

Once the spatial estimates have yielded a smooth continuation, compactness on
the original closed interval bounds all the mixed derivatives. Thus this
consequence is independent of the choice of solution and includes time zero.
It is downstream of continuation and is never used to construct that extension.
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


theorem subcritical_mixed_bounds (hb : IsKahler b) (hT : 0 < T) {S : ℝ} (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℕ → ℕ → ℝ, (∀ k j, 0 < C k j) ∧
    ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      ∃ ψ : ℕ → ℝ → FunR, ∀ j, ∀ t ∈ Ico 0 T,
        (∀ x : X, ψ j t x = iteratedDerivWithin j
          (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x) (Ico 0 T) t) ∧
        (∀ k, scalarCKNorm b (ψ j t) k ≤ C k j) := by
  by_cases ha : ∃ v, IsKahlerRicciFlow b v T
  · obtain ⟨v,hv⟩ := ha
    obtain ⟨_,δ,u,_,_,_,hd,_,hu,heq,_⟩ := subcritical_continuation hb hT hTS hB Ω hχ hv
    have hlt := lt_add_of_pos_right T hd
    let F := flowPotential hu.1 hu.2.2.choose Ω
    have hF := flowPotential_smooth hu.1 hu.2.2.choose Ω
    choose ψ hψ hj using smooth_time_derivative (φ := F) hF
    choose D hD using fun k j ↦ scalarCKNorm_compact hb (φ := ψ j) hlt (hψ j) k
    refine ⟨fun k j ↦ max 1 (D k j),fun k j ↦ zero_lt_one.trans_le (le_max_left ..),?_⟩
    intro w hw
    have he : EqOn F (flowPotential hw.1 hw.2.2.choose Ω) (Ico 0 T) := by
      intro t ht
      refine flowPotential_eq_of_deriv hw.1 hw.2.2.choose Ω (φ := F)
        (flowPotential_zero _ _ Ω (hT.trans hlt)) ?_ ht
      intro s hs x
      have hh := (heq hs).trans (kahlerRicciFlow_unique hv hw s hs)
      rw [← hh]
      exact (flowPotential_deriv hu.1 hu.2.2.choose Ω ⟨hs.1,hs.2.trans hlt⟩ x).mono
        (Ico_subset_Ico_right hlt.le)
    refine ⟨ψ,?_⟩
    intro j t ht
    refine ⟨?_,fun k ↦ (hD k j t ⟨ht.1,ht.2.le⟩).trans (le_max_right ..)⟩
    intro x
    rw [hj j t ⟨ht.1,ht.2.trans hlt⟩ x]
    exact restrict_time_deriv hlt ht (fun _ hs ↦ congrArg (fun a : FunR ↦ a x) (he hs)) j
  exact ⟨fun _ _ ↦ 1,fun _ _ ↦ zero_lt_one,fun v hv ↦ (ha ⟨v,hv⟩).elim⟩

/-- One choice of background from b before both orders in the time-gap argument. -/
theorem mixed_bounds_of_time_gap (hb : IsKahler b)
    (hgap : flowTime b < classTime n X b (firstChernClass b hb)) :
    let T := (flowTime b).toReal
    ∃ (S : ℝ) (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (C : ℕ → ℕ → ℝ),
      T < S ∧ ENNReal.ofReal S < classTime n X b (firstChernClass b hb) ∧
      (∀ t ∈ Icc 0 S, IsKahler (b + t • χ)) ∧ ricciVolume Ω = -χ ∧
      (∀ k j, 0 < C k j) ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow b w T),
      ∃ ψ : ℕ → ℝ → FunR, ∀ j, ∀ t ∈ Ico 0 T,
        (∀ x : X, ψ j t x = iteratedDerivWithin j
          (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x) (Ico 0 T) t) ∧
        (∀ k, scalarCKNorm b (ψ j t) k ≤ C k j) := by
  obtain ⟨hT,S,χ,Ω,hs,hS,hB,hχ⟩ := initial_background hb (positive_flow_time hb) hgap
  obtain ⟨C,h⟩ := subcritical_mixed_bounds hb hT hs hB Ω hχ
  exact ⟨S,χ,Ω,C,hs,hS,hB,hχ,h⟩

end KAWA
