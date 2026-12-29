module

import KAWAGlue
import Mathlib.Util.AssertNoSorry

/-! # Conditional end-to-end test of finite selection

Boucksom, Divisorial Zariski decompositions, Theorem 3.17(ii), pp. 59–60.
The descending chain condition, resolutions and a family of logarithmic
currents realizing the pointwise regularity criterion are open inputs.
This client does not assert existence of any of those inputs.
-/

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
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem finite_reduction {ι : Type*} [Nonempty ι] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hr : HasModifications n X)
    (hdc : WellFounded (fun S T : {Z : Set X // IsAnalyticSubvariety Q Z} ↦ S.val ⊂ T.val))
    (v : ι → X → WithBot ℝ) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hv : ∀ i, Yau.RepresentsCurrent hp α (t i) (v i))
    (hm : ∀ i x, LogModelAt n (v i) x)
    (hreg : ∀ x ∉ integralNull α, ∃ i, v i x ≠ ⊥) :
    ∃ (c : ℝ) (w : X → WithBot ℝ), 0 < c ∧ UpperSemicontinuous w ∧
      (∀ Ω : PositiveVolume n X, Integrable (fun x ↦ (w x).unbotD 0) (positiveVolumeMeasure hp Ω) ∧
        ∀ᵐ x ∂positiveVolumeMeasure hp Ω, w x ≠ ⊥) ∧
      (∀ x, w x = ⊥ ↔ x ∈ integralNull α) ∧ IsAnalyticSubvariety Q (integralNull α) ∧
      (∀ x ∉ integralNull α, w x ≠ ⊥ ∧ ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞
        (fun y ↦ (w y).unbotD 0) x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∉ integralNull α →
        c • metricMatrix p e z ≤ metricMatrix α e z +
          leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (w y).unbotD 0) ∘ e.val.symm)) z) := by
  classical
  let Z : Finset ι → {Z : Set X // IsAnalyticSubvariety Q Z} := fun s ↦
    ⟨⋂ i ∈ s, {x | v i x = ⊥},IsAnalyticSubvariety.biInter
      (W := fun i ↦ {x | v i x = ⊥}) s.finite_toSet
      (fun i _ ↦ weakModel_poles (fun x ↦ (hm i x).weak))⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨_,⟨s,hs,rfl⟩,hmin⟩ := hdc.has_min (Z '' {s : Finset ι | s.Nonempty})
    ⟨_,{i₀},Finset.singleton_nonempty i₀,rfl⟩
  have he : (Z s).val = integralNull α := by
    apply Subset.antisymm
    · intro x hx
      by_contra h
      obtain ⟨i,hi⟩ := hreg x h
      apply hmin (Z (insert i s)) ⟨_,Finset.insert_nonempty _ _,rfl⟩
      apply Set.ssubset_def.mpr
      constructor
      · intro y hy
        exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦
          mem_iInter.mp (mem_iInter.mp hy j) (Finset.mem_insert_of_mem hj)
      · intro hsub
        exact hi (mem_iInter.mp (mem_iInter.mp (hsub hx) i) (Finset.mem_insert_self _ _))
    · intro x hx
      exact mem_iInter.mpr fun i ↦ mem_iInter.mpr fun _ ↦
        null_poles_of_log_current ha (ht i) (hv i) (hm i) hr hx
  have hd : ∃ i ∈ s, Dense {x | v i x ≠ ⊥} := by
    obtain ⟨i,hi⟩ := (show s.Nonempty from hs)
    obtain ⟨_,_,_,hae,_⟩ := hv i
    let μ := riemannianVolumeMeasure (realEuclideanModel n) X (realMetric hp)
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
    exact ⟨i,hi,Measure.dense_of_ae (μ := μ) hae⟩
  obtain ⟨j,w,_,hj,_,hu,hL,hpoles,hA,hf,hl⟩ := finite_log_barrier hp s v t
    (fun i _ ↦ ht i) (fun i _ ↦ hm i) (fun i _ ↦ (hv i).upper_of_log (hm i)) hd
  have hZ : {x | w x = ⊥} = integralNull α := hpoles.trans he
  rw [← hZ]
  exact ⟨t j,w,hj,hu,hL,fun _ ↦ Iff.rfl,hA,fun x hx ↦ ⟨hx,(hf x hx).2⟩,hl⟩

assert_no_sorry finite_reduction
#print axioms finite_reduction

end KAWA.CT
