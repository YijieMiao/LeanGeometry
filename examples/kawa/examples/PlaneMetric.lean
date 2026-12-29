module

public import PlaneAtlas
public import LogDescent
public import RuledLeviPositive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# The Fubini–Study form on the projective plane

The local potential is log(1+|z₀|²+|z₁|²). Squared norms of the
homogeneous lifts differ by squared absolute values of holomorphic units
on the overlaps, which allows descent of the local i∂∂̄ forms.
-/

public section
noncomputable section
namespace KAWA.Plane
open Set Projectivization Filter
open scoped LinearAlgebra.Projectivization Topology Manifold ContDiff
local notation "V" => (Fin 2 → ℂ)
local notation "W" => (Fin 3 → ℂ)
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "R" => ℙ ℂ (Fin 3 → ℂ)
local notation "P" => OnePoint ℂ
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

theorem weight (i k : Fin 3) (z : V)
    (h : (chart i).val.symm z ∈ (chart k).val.source) :
    Ruled.ambientD true z = Complex.normSq (lift i z k) *
      Ruled.ambientD true ((chart k).val ((chart i).val.symm z)) := by
  rw [overlap] at h
  rw [transition]
  fin_cases i <;> fin_cases k <;>
    simp [lift,entry,Ruled.ambientD,Ruled.baseD,Complex.normSq_eq_norm_sq] at h ⊢ <;>
    field_simp <;> ring

/-- The unscaled Fubini–Study form with line integral 2π. -/
@[expose] def fubiniStudy : ↥(closedForms 2 Space) :=
  ⟨_,Ruled.log_descent target_eq (fun _ ↦ Ruled.ambientD true)
    (fun _ ↦ Ruled.ambientD_pos true) (fun _ ↦ Ruled.ambientD_smooth true) (by
      intro e f z h
      obtain ⟨i,rfl⟩ := chart_cases e
      obtain ⟨k,rfl⟩ := chart_cases f
      refine ⟨_,(lift_smooth i k).contDiffAt,(overlap i k z).mp h,?_⟩
      have hz : z ∈ (chart i).val.target := by rw [target_eq];trivial
      filter_upwards [((chart i).val.continuousAt_symm hz).tendsto.eventually
        ((chart k).val.open_source.eventually_mem h)] with y hy
      exact weight i k y hy)⟩

theorem fubiniStudy_local (e : Chart 2 Space) :
    fubiniStudy.val e = localDDC (Real.log ∘ Ruled.ambientD true) := rfl

theorem fubiniStudy_matrix (e : Chart 2 Space) (z : V) :
    metricMatrix fubiniStudy e z = Ruled.ambientM true z := by
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [fubiniStudy_local,localDDC,
    extDeriv_dC_eq ((Ruled.log_ambientD_smooth true z).of_le (by simp)),
    Ruled.ambientM,dotProduct_leviMatrix]

theorem fubiniStudy_kahler : IsKahler fubiniStudy := by
  apply (isKahler_iff_posDef _).mpr
  intro e z hz
  refine ⟨metricMatrix _ _ _,?_,metricMatrix_eval _ _ hz⟩
  rw [fubiniStudy_matrix]
  exact Ruled.ambientM_true_posDef z

end KAWA.Plane
