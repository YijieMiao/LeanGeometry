module

public import RuledPullback
import Mathlib.Tactic.FinCases

/-!
# Pullback on the real (1,1) quotient

The two sections preserve i∂∂̄ of a single global smooth potential.
Consequently each section induces a linear map on the class quotient.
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

local notation "F" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
local notation "G" => C^∞⟮𝓘(ℝ,U), P; 𝓘(ℝ,ℝ), ℝ⟯

theorem sectionMap_comp (φ : F) (j : Bool) (e : Chart 1 P) :
    (φ ∘ sectionMap j) ∘ e.val.symm =
      (φ ∘ (chart (sphereIndex e) j).val.symm) ∘ axis := by
  funext z
  exact congrArg φ (sectionMap_symm j e z)

/-- Restrict a single global potential to either projective line. -/
@[expose] def restrictPotential (j : Bool) (φ : F) : G := by
  refine ⟨φ ∘ sectionMap j,?_⟩
  intro x
  rw [contMDiffAt_iff_source,ModelWithCorners.range_eq_univ,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  let e := achart U x
  change ContDiffAt ℝ ∞ ((φ ∘ sectionMap j) ∘ e.val.symm) (e.val x)
  rw [sectionMap_comp]
  exact (smooth_in_chart φ _ (by rw [target_eq];trivial)).comp _
    (axis.restrictScalars ℝ).contDiff.contDiffAt

theorem restrictPotential_apply (j : Bool) (φ : F) (x : P) :
    restrictPotential j φ x = φ (sectionMap j x) := rfl

theorem restrictForm_ddC (j : Bool) (φ : F) :
    restrictForm j (ddC 2 Surface φ) = ddC 1 P (restrictPotential j φ) := by
  apply Subtype.ext
  funext e z
  ext v
  have hv : v = ![v 0,v 1] := by ext i : 1; fin_cases i <;> rfl
  rw [hv,restrictForm_eval,ddC_apply _ _ (by rw [target_eq];trivial),
    ddC_apply _ _ (by rw [Sphere.target_eq];trivial)]
  have he : restrictPotential j φ ∘ e.val.symm =
      (φ ∘ (chart (sphereIndex e) j).val.symm) ∘ axis := sectionMap_comp φ j e
  rw [he, extDeriv_dC_comp_complex
    ((smooth_in_chart φ _ (by rw [target_eq];trivial)).of_le (by simp))
    axis.contDiff.contDiffAt,axis.fderiv]

/-- The induced linear map on the quotient by global smooth potentials. -/
@[expose] def restrictClass (j : Bool) : H11 2 Surface →ₗ[ℝ] H11 1 P :=
  (ddC 2 Surface).range.mapQ (ddC 1 P).range (restrictForm j) (by
    rintro _ ⟨φ,rfl⟩
    exact ⟨restrictPotential j φ,(restrictForm_ddC j φ).symm⟩)

theorem restrictClass_apply (j : Bool) (w : ↥(closedForms 2 Surface)) :
    restrictClass j (classOf 2 Surface w) = classOf 1 P (restrictForm j w) := rfl

theorem restrictClass_kahler (j : Bool) {α : H11 2 Surface} (h : α ∈ kahlerCone 2 Surface) :
    restrictClass j α ∈ kahlerCone 1 P := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨restrictForm j w,restrictForm_kahler j w hw,rfl⟩

end KAWA.Ruled
