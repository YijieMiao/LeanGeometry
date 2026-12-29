module

public import RuledSectionClass
public import RuledForms
public import FubiniStudy
import Mathlib.Tactic.FinCases

/-!
# Normalization of both divisor periods in KAWA Example 3.16

Write A for the ambient projective pullback and B for the direction
pullback. In the normalization of Example 3.12, the two restrictions
of rA + sB are s times Fubini–Study on E and (r+s) times Fubini–Study
on the strict transform H of the line Z = 0.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Projectivization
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

private theorem sphere_ext (a b : ↥(closedForms 1 P))
    (h : ∀ (e : Chart 1 P) z, metricMatrix a e z 0 0 = metricMatrix b e z 0 0) :
    a = b := by
  apply Subtype.ext
  funext e z
  have hz : z ∈ e.val.target := by rw [Sphere.target_eq]; trivial
  have hm : metricMatrix a e z = metricMatrix b e z := by
    ext i j : 1
    fin_cases i
    fin_cases j
    exact h e z
  ext v
  have hv : v = ![v 0,v 1] := by ext i : 1; fin_cases i <;> rfl
  rw [hv,metricMatrix_eval a e hz,metricMatrix_eval b e hz,hm]

@[simp] theorem restrict_baseForm (j : Bool) :
    restrictForm j baseForm = Sphere.fubiniStudy := by
  apply sphere_ext
  intro e z
  rw [restrictForm_matrix,metricMatrix_baseForm,baseM_eq,Sphere.fubiniStudy_coefficient]
  simp [baseD,axis_apply]

@[simp] theorem restrict_ambientForm (j : Bool) :
    restrictForm j ambientForm = if j then Sphere.fubiniStudy else 0 := by
  apply sphere_ext
  intro e z
  rw [restrictForm_matrix,metricMatrix_ambientForm]
  cases j
  · rw [ambientM_exc _ (by rw [axis_apply];rfl)]
    simp [metricMatrix]
  simp only [ite_true,Sphere.fubiniStudy_coefficient,ambientM_00]
  simp [axis_apply,ambientD,baseD,inv_pow]

theorem restrict_E (r s : ℝ) :
    restrictForm false (r • ambientForm + s • baseForm) = s • Sphere.fubiniStudy := by
  simp

theorem restrict_H (r s : ℝ) :
    restrictForm true (r • ambientForm + s • baseForm) = (r+s) • Sphere.fubiniStudy := by
  simp [add_smul]

theorem restrictClass_E (r s : ℝ) :
    restrictClass false (r • classOf 2 Surface ambientForm + s • classOf 2 Surface baseForm) =
      s • classOf 1 P Sphere.fubiniStudy := by
  rw [← map_smul,← map_smul,← map_add,restrictClass_apply,restrict_E,map_smul]

theorem restrictClass_H (r s : ℝ) :
    restrictClass true (r • classOf 2 Surface ambientForm + s • classOf 2 Surface baseForm) =
      (r+s) • classOf 1 P Sphere.fubiniStudy := by
  rw [← map_smul,← map_smul,← map_add,restrictClass_apply,restrict_H,map_smul]

end KAWA.Ruled
