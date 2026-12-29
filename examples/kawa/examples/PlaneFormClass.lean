module

public import PlaneForms
import Mathlib.Tactic.FinCases

/-!
# Blowdown and restriction to the line on the global (1,1) quotient

The induced pullback on classes is well defined because the potential
of an exact test form pulls back to a single globally smooth potential.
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
local notation "S" => Ruled.Surface
local notation "Λ₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)

local notation "F" => C^∞⟮𝓘(ℝ,V), Space; 𝓘(ℝ,ℝ), ℝ⟯
local notation "G" => C^∞⟮𝓘(ℝ,V), S; 𝓘(ℝ,ℝ), ℝ⟯

theorem potential_adapted (φ : F) (e : Chart 2 S) :
    (φ ∘ Ruled.blowdown) ∘ e.val.symm =
      (φ ∘ (adapted e).val.symm) ∘ localMap e (adapted e) := by
  funext z
  exact congrArg φ ((adapted e).val.left_inv (adapted_mem e z)).symm

@[expose] def blowdownPotential (φ : F) : G := by
  refine ⟨φ ∘ Ruled.blowdown,?_⟩
  intro x
  rw [contMDiffAt_iff_source,ModelWithCorners.range_eq_univ,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  let e := achart V x
  change ContDiffAt ℝ ∞ ((φ ∘ Ruled.blowdown) ∘ e.val.symm) (e.val x)
  rw [potential_adapted]
  exact (smooth_in_chart φ _ (by rw [target_eq];trivial)).comp _
    (((localMap_smooth e _ _ (adapted_mem e _)).of_le (by simp)).restrict_scalars ℝ)

theorem blowdownPotential_apply (φ : F) (x : S) :
    blowdownPotential φ x = φ (Ruled.blowdown x) := rfl

theorem blowdownForm_ddC (φ : F) :
    blowdownForm (ddC 2 Space φ) = ddC 2 S (blowdownPotential φ) := by
  apply Subtype.ext
  funext e z
  ext v
  have hv : v = ![v 0,v 1] := by ext i : 1; fin_cases i <;> rfl
  have he : blowdownPotential φ ∘ e.val.symm =
      (φ ∘ (adapted e).val.symm) ∘ localMap e (adapted e) := potential_adapted φ e
  rw [hv,blowdownForm_eval _ _ _ _ (adapted_mem e z),ddC_apply _ _ (by rw [target_eq];trivial),
    ddC_apply _ _ (by rw [Ruled.target_eq];trivial),he,
    extDeriv_dC_comp_complex
      ((smooth_in_chart φ _ (by rw [target_eq];trivial)).of_le (by simp))
      ((localMap_smooth e _ _ (adapted_mem e z)).of_le (by simp))]
  rfl

@[expose] def blowdownClass : H11 2 Space →ₗ[ℝ] H11 2 S :=
  (ddC 2 Space).range.mapQ (ddC 2 S).range blowdownForm (by
    rintro _ ⟨φ,rfl⟩
    exact ⟨blowdownPotential φ,(blowdownForm_ddC φ).symm⟩)

theorem blowdownClass_apply (p : ↥(closedForms 2 Space)) :
    blowdownClass (classOf 2 Space p) = classOf 2 S (blowdownForm p) := rfl

theorem blowdownClass_fubiniStudy :
    blowdownClass (classOf 2 Space fubiniStudy) = classOf 2 S Ruled.ambientForm := by
  rw [blowdownClass_apply,blowdownForm_fubiniStudy]

@[expose] def lineClass : H11 2 Space →ₗ[ℝ] H11 1 P :=
  (Ruled.restrictClass true).comp blowdownClass

theorem lineClass_apply (p : ↥(closedForms 2 Space)) :
    lineClass (classOf 2 Space p) = classOf 1 P (lineForm p) := rfl

theorem lineClass_fubiniStudy :
    lineClass (classOf 2 Space fubiniStudy) = classOf 1 P Sphere.fubiniStudy := by
  rw [lineClass_apply,lineForm_fubiniStudy]

theorem lineForm_kahler (p : ↥(closedForms 2 Space)) (h : IsKahler p) :
    IsKahler (lineForm p) := by
  intro e z _ u hu
  rw [lineForm,LinearMap.comp_apply,Ruled.restrictForm_eval,blowdownForm_true,map_smul]
  exact h _ _ (by rw [target_eq];trivial) _ ((map_ne_zero_iff _ Ruled.axis_injective).mpr hu)

theorem lineClass_kahler {α : H11 2 Space} (h : α ∈ kahlerCone 2 Space) :
    lineClass α ∈ kahlerCone 1 P := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨lineForm p,lineForm_kahler p hp,rfl⟩

/-- Every pullback from the plane vanishes tangentially to E. -/
theorem exceptional_pullback (p : ↥(closedForms 2 Space)) :
    Ruled.restrictForm false (blowdownForm p) = 0 := by
  apply Subtype.ext
  funext e z
  ext v
  have hv : v = ![v 0,v 1] := by ext k : 1; fin_cases k <;> rfl
  have he (i : Bool) (u : U) :
      fderiv ℂ (project i false) (Ruled.axis z) (Ruled.axis u) = 0 := by
    have ha : project i false ∘ Ruled.axis = fun _ ↦ (0 : V) := by
      funext y
      cases i <;> simp [Ruled.axis_apply,project]
    have hb := fderiv_comp z ((project_smooth i false).differentiable (by simp) (Ruled.axis z))
      Ruled.axis.differentiableAt
    rw [ha,(hasFDerivAt_const (0 : V) z (𝕜 := ℂ)).fderiv,Ruled.axis.fderiv] at hb
    exact DFunLike.congr_fun hb.symm u
  rw [hv,Ruled.restrictForm_eval,blowdownForm_project,he,he]
  exact ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (show ![(0:V),0] 0 = ![(0:V),0] 1 from rfl)
    (show (0:Fin 2) ≠ 1 by decide)

end KAWA.Plane
