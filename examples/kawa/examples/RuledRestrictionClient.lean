module

import RuledSectionPrimitive
import RuledSectionImage
import Mathlib.Util.AssertNoSorry

/-! # Independent client for the two sections and the horizontal primitive -/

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

example : Disjoint (range (sectionMap false)) (range (sectionMap true)) ∧
    range (sectionMap false) = blowdown ⁻¹' {center} ∧
    range (sectionMap true) = {x | (blowdown x).rep 2 = 0} :=
  ⟨disjoint_sections,range_exceptional,range_hyperplane⟩

example (j : Bool) : ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,V) ω (sectionMap j) ∧
    Topology.IsClosedEmbedding (sectionMap j) :=
  ⟨sectionMap_contMDiff j,sectionMap_embedding j⟩

example (j : Bool) (w : ↥(closedForms 2 Surface)) (e : Chart 1 P) (z u v : U) :
    (restrictForm j w).val e z ![u,v] =
      w.val (chart (sphereIndex e) j) ![z 0,0] ![![u 0,0],![v 0,0]] := by
  rw [restrictForm_eval,axis_apply,axis_apply,axis_apply]

example (j : Bool) (w w' : ↥(closedForms 2 Surface)) (t : ℝ) :
    restrictForm j (w - t • w') = restrictForm j w - t • restrictForm j w' := by
  rw [map_sub,map_smul]

example (j : Bool) (φ : C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯) :
    ∃ ψ : C^∞⟮𝓘(ℝ,U), P; 𝓘(ℝ,ℝ), ℝ⟯,
      (∀ x, ψ x = φ (sectionMap j x)) ∧ restrictForm j (ddC 2 Surface φ) = ddC 1 P ψ :=
  ⟨restrictPotential j φ,restrictPotential_apply j φ,restrictForm_ddC j φ⟩

example (j : Bool) (w w' : ↥(closedForms 2 Surface))
    (h : classOf 2 Surface w = classOf 2 Surface w') :
    classOf 1 P (restrictForm j w) = classOf 1 P (restrictForm j w') :=
  congrArg (restrictClass j) h

example (j : Bool) (w : ↥(closedForms 2 Surface)) (h : IsKahler w) :
    classOf 1 P (restrictForm j w) ∈ kahlerCone 1 P :=
  restrictClass_kahler j (show classOf 2 Surface w ∈ kahlerCone 2 Surface from ⟨w,h,rfl⟩)

example (r s : ℝ) :
    restrictForm false (r • ambientForm + s • baseForm) = s • Sphere.fubiniStudy ∧
    restrictForm true (r • ambientForm + s • baseForm) = (r + s) • Sphere.fubiniStudy :=
  ⟨restrict_E r s,restrict_H r s⟩

example (w : ↥(closedForms 2 Surface)) (r s : ℝ)
    (h : classOf 2 Surface w =
      r • classOf 2 Surface ambientForm + s • classOf 2 Surface baseForm) :
    classOf 1 P (restrictForm false w) = s • classOf 1 P Sphere.fubiniStudy ∧
    classOf 1 P (restrictForm true w) = (r+s) • classOf 1 P Sphere.fubiniStudy := by
  rw [← restrictClass_apply,← restrictClass_apply,h,restrictClass_E,restrictClass_H]
  exact ⟨rfl,rfl⟩

example (w : ↥(closedForms 2 Surface)) (j : Bool)
    (hw : classOf 1 P (restrictForm j w) = 0) :
    ∃ γ : Bool → V → V →L[ℝ] ℝ, (∀ i, ContDiff ℝ ∞ (γ i)) ∧
      (∀ i z u v, fderiv ℝ (γ i) z u v - fderiv ℝ (γ i) z v u =
        w.val (chart i j) ![z 0,0] ![![u 0,0],![v 0,0]]) ∧
      ∀ i k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
        γ i z v = γ k ((chart k j).val ((chart i j).val.symm z))
          (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) :=
  section_primitive w j hw

assert_no_sorry KAWA.Ruled.includeLine
assert_no_sorry KAWA.Ruled.includeLine_injective
assert_no_sorry KAWA.Ruled.hyperplane
assert_no_sorry KAWA.Ruled.sectionMap
assert_no_sorry KAWA.Ruled.sectionMap_base
assert_no_sorry KAWA.Ruled.sectionMap_false
assert_no_sorry KAWA.Ruled.sectionMap_true
assert_no_sorry KAWA.Ruled.sectionMap_injective
assert_no_sorry KAWA.Ruled.sphereIndex
assert_no_sorry KAWA.Ruled.sphereIndex_finite
assert_no_sorry KAWA.Ruled.sphereIndex_reciprocal
assert_no_sorry KAWA.Ruled.axis
assert_no_sorry KAWA.Ruled.axis_apply
assert_no_sorry KAWA.Ruled.axis_injective
assert_no_sorry KAWA.Ruled.sectionMap_symm
assert_no_sorry KAWA.Ruled.sectionMap_mem
assert_no_sorry KAWA.Ruled.sectionMap_contMDiff
assert_no_sorry KAWA.Ruled.sectionMap_embedding
assert_no_sorry KAWA.Ruled.sectionMap_coords
assert_no_sorry KAWA.Ruled.sectionMap_change
assert_no_sorry KAWA.Ruled.restrictRaw
assert_no_sorry KAWA.Ruled.restrictRaw_eval
assert_no_sorry KAWA.Ruled.restrictRaw_mem
assert_no_sorry KAWA.Ruled.restrictForm
assert_no_sorry KAWA.Ruled.restrictForm_eval
assert_no_sorry KAWA.Ruled.restrictForm_matrix
assert_no_sorry KAWA.Ruled.restrictForm_kahler
assert_no_sorry KAWA.Ruled.sectionMap_comp
assert_no_sorry KAWA.Ruled.restrictPotential
assert_no_sorry KAWA.Ruled.restrictPotential_apply
assert_no_sorry KAWA.Ruled.restrictForm_ddC
assert_no_sorry KAWA.Ruled.restrictClass
assert_no_sorry KAWA.Ruled.restrictClass_apply
assert_no_sorry KAWA.Ruled.restrictClass_kahler
assert_no_sorry KAWA.Ruled.restrict_baseForm
assert_no_sorry KAWA.Ruled.restrict_ambientForm
assert_no_sorry KAWA.Ruled.restrict_E
assert_no_sorry KAWA.Ruled.restrict_H
assert_no_sorry KAWA.Ruled.restrictClass_E
assert_no_sorry KAWA.Ruled.restrictClass_H
assert_no_sorry KAWA.Ruled.sphereChart
assert_no_sorry KAWA.Ruled.sphereIndex_sphereChart
assert_no_sorry KAWA.Ruled.dropFiber
assert_no_sorry KAWA.Ruled.axis_dropFiber
assert_no_sorry KAWA.Ruled.base_sphereChart
assert_no_sorry KAWA.Ruled.horizontalPotential
assert_no_sorry KAWA.Ruled.horizontalPotential_smooth
assert_no_sorry KAWA.Ruled.horizontalPotential_eq
assert_no_sorry KAWA.Ruled.horizontalPotential_change
assert_no_sorry KAWA.Ruled.horizontalCov
assert_no_sorry KAWA.Ruled.horizontalCov_smooth
assert_no_sorry KAWA.Ruled.horizontalCov_eval
assert_no_sorry KAWA.Ruled.horizontalCov_change
assert_no_sorry KAWA.Ruled.horizontalCov_deriv
assert_no_sorry KAWA.Ruled.section_primitive
assert_no_sorry KAWA.Ruled.hyperplane_blowdown
assert_no_sorry KAWA.Ruled.center_last_ne
assert_no_sorry KAWA.Ruled.hyperplane_last
assert_no_sorry KAWA.Ruled.range_hyperplane
assert_no_sorry KAWA.Ruled.disjoint_sections

#print axioms KAWA.Ruled.includeLine
#print axioms KAWA.Ruled.includeLine_injective
#print axioms KAWA.Ruled.hyperplane
#print axioms KAWA.Ruled.sectionMap
#print axioms KAWA.Ruled.sectionMap_base
#print axioms KAWA.Ruled.sectionMap_false
#print axioms KAWA.Ruled.sectionMap_true
#print axioms KAWA.Ruled.sectionMap_injective
#print axioms KAWA.Ruled.sphereIndex
#print axioms KAWA.Ruled.sphereIndex_finite
#print axioms KAWA.Ruled.sphereIndex_reciprocal
#print axioms KAWA.Ruled.axis
#print axioms KAWA.Ruled.axis_apply
#print axioms KAWA.Ruled.axis_injective
#print axioms KAWA.Ruled.sectionMap_symm
#print axioms KAWA.Ruled.sectionMap_mem
#print axioms KAWA.Ruled.sectionMap_contMDiff
#print axioms KAWA.Ruled.sectionMap_embedding
#print axioms KAWA.Ruled.sectionMap_coords
#print axioms KAWA.Ruled.sectionMap_change
#print axioms KAWA.Ruled.restrictRaw
#print axioms KAWA.Ruled.restrictRaw_eval
#print axioms KAWA.Ruled.restrictRaw_mem
#print axioms KAWA.Ruled.restrictForm
#print axioms KAWA.Ruled.restrictForm_eval
#print axioms KAWA.Ruled.restrictForm_matrix
#print axioms KAWA.Ruled.restrictForm_kahler
#print axioms KAWA.Ruled.sectionMap_comp
#print axioms KAWA.Ruled.restrictPotential
#print axioms KAWA.Ruled.restrictPotential_apply
#print axioms KAWA.Ruled.restrictForm_ddC
#print axioms KAWA.Ruled.restrictClass
#print axioms KAWA.Ruled.restrictClass_apply
#print axioms KAWA.Ruled.restrictClass_kahler
#print axioms KAWA.Ruled.restrict_baseForm
#print axioms KAWA.Ruled.restrict_ambientForm
#print axioms KAWA.Ruled.restrict_E
#print axioms KAWA.Ruled.restrict_H
#print axioms KAWA.Ruled.restrictClass_E
#print axioms KAWA.Ruled.restrictClass_H
#print axioms KAWA.Ruled.sphereChart
#print axioms KAWA.Ruled.sphereIndex_sphereChart
#print axioms KAWA.Ruled.dropFiber
#print axioms KAWA.Ruled.axis_dropFiber
#print axioms KAWA.Ruled.base_sphereChart
#print axioms KAWA.Ruled.horizontalPotential
#print axioms KAWA.Ruled.horizontalPotential_smooth
#print axioms KAWA.Ruled.horizontalPotential_eq
#print axioms KAWA.Ruled.horizontalPotential_change
#print axioms KAWA.Ruled.horizontalCov
#print axioms KAWA.Ruled.horizontalCov_smooth
#print axioms KAWA.Ruled.horizontalCov_eval
#print axioms KAWA.Ruled.horizontalCov_change
#print axioms KAWA.Ruled.horizontalCov_deriv
#print axioms KAWA.Ruled.section_primitive
#print axioms KAWA.Ruled.hyperplane_blowdown
#print axioms KAWA.Ruled.center_last_ne
#print axioms KAWA.Ruled.hyperplane_last
#print axioms KAWA.Ruled.range_hyperplane
#print axioms KAWA.Ruled.disjoint_sections

end KAWA.Ruled
