module

public import LogDescent
public import RuledWeights

/-! # The projective and ruling forms on the one-point blowup -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


private theorem near_overlap (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    ∀ᶠ y in 𝓝 z, (chart i j).val.symm y ∈ (chart k l).val.source :=
  ((continuous_param i j).continuousAt (x := z)).tendsto.eventually
    ((chart k l).val.open_source.eventually_mem h)

/-- Pullback of the unscaled Fubini–Study form along the direction map. -/
@[expose] def baseForm : ↥(closedForms 2 Surface) :=
  ⟨_,log_descent target_eq (fun _ ↦ baseD) (fun _ ↦ baseD_pos) (fun _ ↦ baseD_smooth) (by
    intro e f z h
    obtain ⟨i,j,rfl⟩ := chart_cases e
    obtain ⟨k,l,rfl⟩ := chart_cases f
    exact ⟨_,(direction_smooth i (baseSlot k)).contDiffAt, ((overlap i j k l z).mp h).1,
      (near_overlap i j k l z h).mono fun y hy ↦ (weights i j k l y hy).1⟩)⟩

/-- Pullback along the blowdown, computed with the homogeneous lift on each patch. -/
@[expose] def ambientForm : ↥(closedForms 2 Surface) :=
  ⟨_,log_descent target_eq (fun e ↦ ambientD (fiberIndex e))
    (fun _ ↦ ambientD_pos _) (fun _ ↦ ambientD_smooth _) (by
    intro e f z h
    obtain ⟨i,j,rfl⟩ := chart_cases e
    obtain ⟨k,l,rfl⟩ := chart_cases f
    simp only [fiberIndex_chart]
    exact ⟨_,(point_smooth i j (slot k l)).contDiffAt, ((overlap i j k l z).mp h).2,
      (near_overlap i j k l z h).mono fun y hy ↦ (weights i j k l y hy).2⟩)⟩

theorem baseForm_apply (e : Chart 2 Surface) :
    baseForm.val e = localDDC (Real.log ∘ baseD) := rfl

theorem ambientForm_apply (e : Chart 2 Surface) :
    ambientForm.val e = localDDC (Real.log ∘ ambientD (fiberIndex e)) := rfl

theorem metricMatrix_baseForm (i j : Bool) (z : V) :
    metricMatrix baseForm (chart i j) z = baseM z := by
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [baseForm_apply,localDDC,extDeriv_dC_eq ((log_baseD_smooth z).of_le (by simp)),
    baseM,dotProduct_leviMatrix]

theorem metricMatrix_ambientForm (i j : Bool) (z : V) :
    metricMatrix ambientForm (chart i j) z = ambientM j z := by
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [ambientForm_apply,fiberIndex_chart,localDDC,
    extDeriv_dC_eq ((log_ambientD_smooth j z).of_le (by simp)),ambientM,dotProduct_leviMatrix]

theorem weighted_matrix (r s : ℝ) (i j : Bool) (z : V) :
    metricMatrix (r • ambientForm + s • baseForm) (chart i j) z =
      r • ambientM j z + s • baseM z := by
  rw [metricMatrix_add,metricMatrix_smul,metricMatrix_smul,
    metricMatrix_ambientForm,metricMatrix_baseForm]

end KAWA.Ruled
