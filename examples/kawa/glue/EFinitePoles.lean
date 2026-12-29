module

public import EAbove
public import EPair
public import LeanGeometry.Geometry.Complex.AnalyticOperations

/-! # A common barrier from finitely many logarithmic candidates

This is the finite intersection step for the pole set in KAWA 4.9.
The output is smooth off an analytic set. It need not have a smooth
logarithmic remainder along that set.
-/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Function IsManifold
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 2100000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)}
local notation "Q" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Q), X; 𝓘(ℝ, ℝ), ℝ⟯

open MeasureTheory

/-- Arbitrary real weights and unrelated local generators are allowed.
The least of the original strict constants works on the entire complement
of the common pole set. A single dense finite branch suffices for L¹. -/
theorem finite_log_barrier {ι : Type*} (hp : IsKahler p) (s : Finset ι)
    (v : ι → X → WithBot ℝ) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i)
    (hm : ∀ i ∈ s, ∀ x, LogModelAt n (v i) x)
    (hl : ∀ i ∈ s, ∀ x, UpperLeviAt p α (c i) (v i) x)
    (hd : ∃ i ∈ s, Dense {x | v i x ≠ ⊥}) :
    ∃ (j : ι) (w : X → WithBot ℝ), j ∈ s ∧ 0 < c j ∧ (∀ i ∈ s, c j ≤ c i) ∧
      UpperSemicontinuous w ∧
      (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥) ∧
      {x | w x = ⊥} = ⋂ i ∈ s, {x | v i x = ⊥} ∧
      IsAnalyticSubvariety Q {x | w x = ⊥} ∧
      (∀ x, w x ≠ ⊥ → ContinuousAt w x ∧
        ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (w y).unbotD 0) x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → w (e.val.symm z) ≠ ⊥ →
        c j • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (w y).unbotD 0) ∘ e.val.symm)) z) := by
  obtain ⟨i,hi,hdi⟩ := hd
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image c ⟨i,hi⟩
  have hh : ∀ k ∈ s, RegularBound p α (c j) (v k) :=
    fun k hk ↦ regularBound_of_model (hm k hk)
      (fun x ↦ (hl k hk x).weaken hp (hmin k hk))
  obtain ⟨w,hw,hle,he⟩ := (hh i hi).finite_inter s v hh
  have hpol : {x | w x = ⊥} = ⋂ k ∈ s, {x | v k x = ⊥} := by
    ext x
    simp only [Set.mem_ofPred_eq,he,Set.mem_iInter]
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨h i hi,h⟩⟩
  refine ⟨j,w,hj,hc j hj,hmin,hw.1.upperSemicontinuous,
    volume_of_minorant hp (fun x ↦ (hm i hi x).weak) hdi hw.1 hle,hpol,?_,
    fun x hx ↦ ⟨hw.1.continuousAt,hw.smooth x hx⟩,fun e z hz hx ↦ (hw.2 e z hz hx).2⟩
  rw [hpol]
  exact IsAnalyticSubvariety.biInter (W := fun k ↦ {x | v k x = ⊥}) s.finite_toSet
    (fun k hk ↦ weakModel_poles (fun x ↦ (hm k hk x).weak))

end KAWA.CT
