module

public import SectionBoundaryRay
public import SectionKahlerNull
public import SectionWeightedRicci
public import SectionRayBarrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# A barrier for any nef and big class on the one-point blowup

No flow hypothesis is needed. The pole set is computed with a smooth
semipositive representative, and the lower bound uses the prescribed
representative. Both the Kähler interior and the full boundary ray occur.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexOrder
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "L" => ((2 * Real.pi)⁻¹ • ambientForm)

open scoped MatrixOrder
private local instance : MeasurableSpace Surface := borel Surface


theorem blowup_barrier {p β : ↥(closedForms 2 Surface)} (hp : IsKahler p)
    (hn : IsNef 2 Surface (classOf 2 Surface β)) (ht : 0 < topPowerIntegral hp β) :
    ∃ (q : ↥(closedForms 2 Surface)) (ψ : Surface → WithBot ℝ),
      classOf 2 Surface q = classOf 2 Surface β ∧
      (∀ (f : Chart 2 Surface) z, z ∈ f.val.target → (metricMatrix q f z).PosSemidef) ∧
      (surfaceNullLocus q = ∅ ∨ surfaceNullLocus q = range exceptional) ∧
      UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
      (∀ Θ : PositiveVolume 2 Surface,
        Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
      (∀ x, ψ x = ⊥ ↔ x ∈ surfaceNullLocus q) ∧
      (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target →
        e.val.symm z ∉ surfaceNullLocus q →
        ε • metricMatrix p e z ≤ metricMatrix β e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z) := by
  by_cases hk : classOf 2 Surface β ∈ kahlerCone 2 Surface
  · obtain ⟨q,hq,he⟩ := hk
    obtain ⟨u,h,hu⟩ := nonpositive_change he
    obtain ⟨r,hr,hp'⟩ := negative_background_time hq p
    let ψ := fun x ↦ (u x : WithBot ℝ)
    have he' : (fun x ↦ (ψ x).unbotD 0) = u := by ext; simp [ψ]
    have hc : Continuous ψ := WithBot.continuous_coe.comp u.contMDiff.continuous
    refine ⟨q,ψ,he,fun f _ hz ↦ (metricMatrix_posDef hq f hz).posSemidef,
      Or.inl (kahler_null_empty hq),hc.upperSemicontinuous,
      fun x ↦ WithBot.coe_le_coe.mpr (hu x),?_,?_,?_, -r,neg_pos.mpr hr,?_⟩
    · intro Θ
      let : IsFiniteMeasure (positiveVolumeMeasure hp Θ) := positiveVolumeMeasure_isFiniteMeasure hp Θ
      let : BorelSpace Surface := ⟨rfl⟩
      rw [he']
      exact ⟨u.contMDiff.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _),Eventually.of_forall fun _ ↦ WithBot.coe_ne_bot⟩
    · intro x
      simp [ψ,kahler_null_empty hq]
    · intro x _
      rw [he']
      exact ⟨hc.continuousAt,u.contMDiff x⟩
    · intro e z hz _
      rw [he',← metricMatrix_ddC u e hz,← metricMatrix_add,← h,neg_smul,neg_le_iff_add_nonneg]
      have h' := (metricMatrix_posDef hp' e hz).posSemidef.nonneg
      rw [metricMatrix_add,metricMatrix_smul] at h'
      simpa only [add_comm] using h'
  obtain ⟨s,hs,he⟩ := nef_big_boundary_ray hp hn ht hk
  obtain ⟨u,h,hu⟩ := nonpositive_change he
  obtain ⟨hsc,hneg,hbot,hreg,hint,_⟩ := shifted_pole_properties hp hs u hu
  obtain ⟨ε,hε,hbar⟩ := exceptional_barrier p hs
  have hnul := null_ambient_ray (mul_pos zero_lt_two hs)
  refine ⟨_,_,he,?_,Or.inr hnul,hsc,hneg,hint,fun x ↦ (hbot x).trans (by rw [hnul]),
    hreg,ε,hε,?_⟩
  · intro f z hz
    let c := (2*s) * (2 * Real.pi)
    have heq : (2*s) • ambientForm = c • L := by
      unfold c
      rw [mul_smul (2*s) (2*Real.pi),smul_inv_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    rw [heq,metricMatrix_smul,← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (by unfold c; positivity) (normalized_ambient_semipositive f hz).nonneg
  · intro e z hz hx
    rw [hnul] at hx
    have hh := shifted_weighted_levi hs u h 1 0 e z hz hx
    simp only [one_mul,sub_self,zero_mul,add_zero] at hh
    exact (hbar e z hz ((poleWeight_pos_iff hs _).mpr hx)).trans_eq hh.symm

end KAWA.Ruled
