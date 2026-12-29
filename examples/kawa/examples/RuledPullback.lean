module

public import RuledSections
public import LeanGeometry.Geometry.Kahler.MetricDensity
import Mathlib.Tactic.FinCases

/-!
# Restriction to the two sections as a linear operation on closed forms

In the adapted coordinates, pullback is composition with the real
restriction of the complex linear inclusion of the first coordinate.
The coordinate changes intertwine these inclusions on tangent vectors.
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

open Matrix

@[expose] def restrictRaw (j : Bool) (w : ↥(closedForms 2 Surface)) : RawForm 1 P :=
  fun e z ↦ (w.val (chart (sphereIndex e) j) (axis z)).compContinuousLinearMap
    (axis.restrictScalars ℝ)

theorem restrictRaw_eval (j : Bool) (w : ↥(closedForms 2 Surface)) (e : Chart 1 P) (z u v : U) :
    restrictRaw j w e z ![u,v] =
      w.val (chart (sphereIndex e) j) (axis z) ![axis u,axis v] := by
  rw [restrictRaw,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

private theorem restrict_smooth (j : Bool) (w : ↥(closedForms 2 Surface))
    (e : Chart 1 P) (z : U) : ContDiffAt ℝ ∞ (restrictRaw j w e) z ∧
      extDeriv (restrictRaw j w e) z = 0 := by
  let f := chart (sphereIndex e) j
  let a := axis.restrictScalars ℝ
  have hz : a z ∈ f.val.target := by rw [target_eq];trivial
  obtain ⟨hw,hd,_⟩ := w.property.2.1 f (a z) hz
  constructor
  · let T : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (U [⋀^Fin 2]→L[ℝ] ℝ) :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM a
    exact T.contDiff.contDiffAt.comp z (hw.comp z a.contDiff.contDiffAt)
  have hr := extDeriv_pullback (f := a) (𝕜 := ℝ) («ω» := w.val f) (x := z)
    (hw.differentiableAt (by simp)) (a.contDiff (n := ∞)).contDiffAt (by simp)
  simp only [a.fderiv,hd] at hr
  refine hr.trans ?_
  ext v
  rfl

private theorem restrictHerm (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : U) :
    star (axis u) ⬝ᵥ (A *ᵥ axis v) =
    star u ⬝ᵥ (A.submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0) *ᵥ v) := by
  simp [axis_apply,dotProduct,mulVec,Fin.sum_univ_two]

theorem restrictRaw_mem (j : Bool) (w : ↥(closedForms 2 Surface)) :
    restrictRaw j w ∈ closedForms 1 P := by
  refine ⟨fun e z h ↦ (h (by rw [Sphere.target_eq]; trivial)).elim,?_,?_⟩
  · intro e z _
    obtain ⟨hs,hd⟩ := restrict_smooth j w e z
    obtain ⟨A,hA,ha⟩ := (w.property.2.1 (chart (sphereIndex e) j) (axis z)
      (by rw [target_eq];trivial)).2.2
    refine ⟨hs,hd,_,hA.submatrix (fun _ : Fin 1 ↦ 0),?_⟩
    intro u v
    rw [restrictRaw_eval,ha,restrictHerm]
  intro e f z _ h u v
  have hm := sectionMap_mem j f _ h
  rw [sectionMap_symm j e] at hm
  rw [restrictRaw_eval,restrictRaw_eval,w.property.2.2 _ _ _ (by rw [target_eq]; trivial) hm,
    sectionMap_change j e f z h,sectionMap_change j e f z h,← sectionMap_symm,
    sectionMap_coords _ _ h]

/-- Pullback of any closed real (1,1) form by either section. -/
@[expose] def restrictForm (j : Bool) : ↥(closedForms 2 Surface) →ₗ[ℝ] ↥(closedForms 1 P) where
  toFun w := ⟨restrictRaw j w,restrictRaw_mem j w⟩
  map_add' _ _ := by apply Subtype.ext; funext e z; ext v; rfl
  map_smul' _ _ := by apply Subtype.ext; funext e z; ext v; rfl

theorem restrictForm_eval (j : Bool) (w : ↥(closedForms 2 Surface)) (e : Chart 1 P) (z u v : U) :
    (restrictForm j w).val e z ![u,v] =
      w.val (chart (sphereIndex e) j) (axis z) ![axis u,axis v] :=
  restrictRaw_eval j w e z u v

theorem restrictForm_matrix (j : Bool) (w : ↥(closedForms 2 Surface)) (e : Chart 1 P) (z : U) :
    metricMatrix (restrictForm j w) e z 0 0 =
      metricMatrix w (chart (sphereIndex e) j) (axis z) 0 0 := by
  let A := metricMatrix w (chart (sphereIndex e) j) (axis z)
  have hm : metricMatrix (restrictForm j w) e z =
      A.submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0) := by
    apply metricMatrix_eq_of_eval
    intro u v
    rw [restrictForm_eval,metricMatrix_eval _ _ (by rw [target_eq];trivial),restrictHerm]
  rw [hm]
  rfl

theorem restrictForm_kahler (j : Bool) (w : ↥(closedForms 2 Surface)) (h : IsKahler w) :
    IsKahler (restrictForm j w) := by
  intro e z _ u hu
  rw [restrictForm_eval,map_smul]
  exact h _ _ (by rw [target_eq];trivial) _ ((map_ne_zero_iff axis axis_injective).mpr hu)

end KAWA.Ruled
