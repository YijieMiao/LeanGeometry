module

import PlaneAdaptedForms
import Mathlib.Util.AssertNoSorry

/-! # Client of adapted coordinates for an arbitrary point and line -/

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

example (F : W ≃ₗ[ℂ] W) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω (automorphism F) ∧
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω (automorphism F).symm :=
  ⟨automorphism_contMDiff F,automorphism_symm_contMDiff F⟩

example (F : W ≃ₗ[ℂ] W) :
    classOf 2 Space (biholoPull (projectiveDiffeomorph F) fubiniStudy) =
      classOf 2 Space fubiniStudy ∧
    ∃ φ : C^∞⟮𝓘(ℝ,V), Space; 𝓘(ℝ,ℝ), ℝ⟯,
      (∀ x, φ x = Real.log (normSum (F x.rep) / normSum x.rep)) ∧
      biholoPull (projectiveDiffeomorph F) fubiniStudy = fubiniStudy + ddC 2 Space φ :=
  ⟨biholoPull_fubiniStudy_class F,automorphismPotential F,fun _ ↦ rfl,biholoPull_fubiniStudy F⟩

example (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0) :
    ∃ g : Diffeomorph 𝓘(ℂ,V) 𝓘(ℂ,V) Space Space ω,
      g Ruled.center = p ∧ range (g ∘ line) = {x | ℓ x.rep = 0} ∧
      classOf 2 Space (biholoPull g fubiniStudy) = classOf 2 Space fubiniStudy :=
  ⟨projectiveDiffeomorph (adapt p ℓ h),adapt_center p ℓ h,adapt_line p ℓ h,
    biholoPull_fubiniStudy_class _⟩

example (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0) :
    ∃ π : S → Space, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω π ∧ Function.Surjective π ∧
      π ⁻¹' {p} = range Ruled.exceptional ∧ π ⁻¹' {x | ℓ x.rep = 0} = range Ruled.hyperplane ∧
      Topology.IsClosedEmbedding (π ∘ Ruled.hyperplane) ∧
      (∃ f : ↥(π ⁻¹' {p}ᶜ) ≃ₜ ↥({p}ᶜ : Set Space), ∀ x, (f x).val = π x.val) :=
  ⟨adaptedBlowdown p ℓ h,adaptedBlowdown_contMDiff p ℓ h,adaptedBlowdown_surjective p ℓ h,
    adaptedBlowdown_exceptional p ℓ h,adaptedBlowdown_hyperplane p ℓ h,adaptedLine_embedding p ℓ h,
    adaptedPunctured p ℓ h,adaptedPunctured_apply p ℓ h⟩

example (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0) (a : ↥(closedForms 2 Space))
    (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (hz : adaptedBlowdown p ℓ h (e.val.symm z) ∈ f.val.source) (u v : V) :
    (adaptedBlowdownForm p ℓ h a).val e z ![u,v] =
      a.val f (f.val (adaptedBlowdown p ℓ h (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ adaptedBlowdown p ℓ h ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ adaptedBlowdown p ℓ h ∘ e.val.symm) z v] :=
  adaptedBlowdownForm_eval p ℓ h a e f z hz u v

example (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0) (a : ↥(closedForms 2 Space))
    (e : Chart 1 P) (f : Chart 2 Space) (z : U)
    (hz : adaptedBlowdown p ℓ h (Ruled.hyperplane (e.val.symm z)) ∈ f.val.source) (u v : U) :
    (adaptedLineForm p ℓ h a).val e z ![u,v] =
      a.val f (f.val (adaptedBlowdown p ℓ h (Ruled.hyperplane (e.val.symm z))))
        ![fderiv ℂ (f.val ∘ adaptedBlowdown p ℓ h ∘ Ruled.hyperplane ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ adaptedBlowdown p ℓ h ∘ Ruled.hyperplane ∘ e.val.symm) z v] :=
  adaptedLineForm_eval p ℓ h a e f z hz u v

example (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0) (a : ↥(closedForms 2 Space)) :
    Ruled.restrictForm false (adaptedBlowdownForm p ℓ h a) = 0 ∧
    Ruled.restrictForm true (adaptedBlowdownForm p ℓ h a) = adaptedLineForm p ℓ h a ∧
    classOf 2 S (adaptedBlowdownForm p ℓ h fubiniStudy) = classOf 2 S Ruled.ambientForm ∧
    classOf 1 P (adaptedLineForm p ℓ h fubiniStudy) = classOf 1 P Sphere.fubiniStudy :=
  ⟨adaptedBlowdownForm_exceptional p ℓ h a,adaptedBlowdownForm_line p ℓ h a,
    adaptedBlowdownForm_class p ℓ h,adaptedLineForm_class p ℓ h⟩

assert_no_sorry KAWA.Plane.inverse_projective
assert_no_sorry KAWA.Plane.automorphism
assert_no_sorry KAWA.Plane.automorphism_mk
assert_no_sorry KAWA.Plane.automorphism_symm
assert_no_sorry KAWA.Plane.transform_coords
assert_no_sorry KAWA.Plane.transform_overlap
assert_no_sorry KAWA.Plane.transform_lift_smooth
assert_no_sorry KAWA.Plane.transform_smooth
assert_no_sorry KAWA.Plane.automorphism_contMDiff
assert_no_sorry KAWA.Plane.automorphism_symm_contMDiff
assert_no_sorry KAWA.Plane.line_finrank
assert_no_sorry KAWA.Plane.lineFrame
assert_no_sorry KAWA.Plane.adaptLinear
assert_no_sorry KAWA.Plane.adaptLinear_last
assert_no_sorry KAWA.Plane.adaptLinear_injective
assert_no_sorry KAWA.Plane.adapt
assert_no_sorry KAWA.Plane.adapt_last
assert_no_sorry KAWA.Plane.adapt_vector
assert_no_sorry KAWA.Plane.adapt_center
assert_no_sorry KAWA.Plane.adapt_hyperplane_iff
assert_no_sorry KAWA.Plane.adapt_line
assert_no_sorry KAWA.Plane.adaptedBlowdown
assert_no_sorry KAWA.Plane.adaptedBlowdown_contMDiff
assert_no_sorry KAWA.Plane.adaptedBlowdown_surjective
assert_no_sorry KAWA.Plane.adaptedBlowdown_center_iff
assert_no_sorry KAWA.Plane.adaptedBlowdown_exceptional
assert_no_sorry KAWA.Plane.adaptedBlowdown_hyperplane
assert_no_sorry KAWA.Plane.adaptedBlowdown_line
assert_no_sorry KAWA.Plane.adaptedLine_contMDiff
assert_no_sorry KAWA.Plane.adaptedLine_embedding
assert_no_sorry KAWA.Plane.adaptedBlowdown_injective_off_center
assert_no_sorry KAWA.Plane.adaptedPunctured
assert_no_sorry KAWA.Plane.adaptedPunctured_apply
assert_no_sorry KAWA.Plane.normSum
assert_no_sorry KAWA.Plane.normSum_smul
assert_no_sorry KAWA.Plane.normSum_lift
assert_no_sorry KAWA.Plane.normSum_ratio
assert_no_sorry KAWA.Plane.logRatio
assert_no_sorry KAWA.Plane.logRatio_mk
assert_no_sorry KAWA.Plane.logRatio_chart
assert_no_sorry KAWA.Plane.logRatio_eventually
assert_no_sorry KAWA.Plane.logRatio_smooth
assert_no_sorry KAWA.Plane.automorphismPotential
assert_no_sorry KAWA.Plane.localDDC_logRatio
assert_no_sorry KAWA.Plane.transformedFS
assert_no_sorry KAWA.Plane.transformedFS_local
assert_no_sorry KAWA.Plane.transformedFS_pullback
assert_no_sorry KAWA.Plane.transformedFS_class
assert_no_sorry KAWA.Plane.transform_derivative_injective
assert_no_sorry KAWA.Plane.transformedFS_kahler
assert_no_sorry KAWA.Plane.projectiveDiffeomorph
assert_no_sorry KAWA.Plane.projectiveDiffeomorph_apply
assert_no_sorry KAWA.Plane.biholoPull_fubiniStudy
assert_no_sorry KAWA.Plane.biholoPull_fubiniStudy_class
assert_no_sorry KAWA.Plane.adaptedBlowdownForm
assert_no_sorry KAWA.Plane.adaptedLineForm
assert_no_sorry KAWA.Plane.adaptedBlowdownForm_eval
assert_no_sorry KAWA.Plane.adaptedLineForm_eval
assert_no_sorry KAWA.Plane.adaptedBlowdownForm_class
assert_no_sorry KAWA.Plane.adaptedLineForm_class
assert_no_sorry KAWA.Plane.adaptedBlowdownForm_exceptional
assert_no_sorry KAWA.Plane.adaptedBlowdownForm_line

#print axioms KAWA.Plane.inverse_projective
#print axioms KAWA.Plane.automorphism
#print axioms KAWA.Plane.automorphism_mk
#print axioms KAWA.Plane.automorphism_symm
#print axioms KAWA.Plane.transform_coords
#print axioms KAWA.Plane.transform_overlap
#print axioms KAWA.Plane.transform_lift_smooth
#print axioms KAWA.Plane.transform_smooth
#print axioms KAWA.Plane.automorphism_contMDiff
#print axioms KAWA.Plane.automorphism_symm_contMDiff
#print axioms KAWA.Plane.line_finrank
#print axioms KAWA.Plane.lineFrame
#print axioms KAWA.Plane.adaptLinear
#print axioms KAWA.Plane.adaptLinear_last
#print axioms KAWA.Plane.adaptLinear_injective
#print axioms KAWA.Plane.adapt
#print axioms KAWA.Plane.adapt_last
#print axioms KAWA.Plane.adapt_vector
#print axioms KAWA.Plane.adapt_center
#print axioms KAWA.Plane.adapt_hyperplane_iff
#print axioms KAWA.Plane.adapt_line
#print axioms KAWA.Plane.adaptedBlowdown
#print axioms KAWA.Plane.adaptedBlowdown_contMDiff
#print axioms KAWA.Plane.adaptedBlowdown_surjective
#print axioms KAWA.Plane.adaptedBlowdown_center_iff
#print axioms KAWA.Plane.adaptedBlowdown_exceptional
#print axioms KAWA.Plane.adaptedBlowdown_hyperplane
#print axioms KAWA.Plane.adaptedBlowdown_line
#print axioms KAWA.Plane.adaptedLine_contMDiff
#print axioms KAWA.Plane.adaptedLine_embedding
#print axioms KAWA.Plane.adaptedBlowdown_injective_off_center
#print axioms KAWA.Plane.adaptedPunctured
#print axioms KAWA.Plane.adaptedPunctured_apply
#print axioms KAWA.Plane.normSum
#print axioms KAWA.Plane.normSum_smul
#print axioms KAWA.Plane.normSum_lift
#print axioms KAWA.Plane.normSum_ratio
#print axioms KAWA.Plane.logRatio
#print axioms KAWA.Plane.logRatio_mk
#print axioms KAWA.Plane.logRatio_chart
#print axioms KAWA.Plane.logRatio_eventually
#print axioms KAWA.Plane.logRatio_smooth
#print axioms KAWA.Plane.automorphismPotential
#print axioms KAWA.Plane.localDDC_logRatio
#print axioms KAWA.Plane.transformedFS
#print axioms KAWA.Plane.transformedFS_local
#print axioms KAWA.Plane.transformedFS_pullback
#print axioms KAWA.Plane.transformedFS_class
#print axioms KAWA.Plane.transform_derivative_injective
#print axioms KAWA.Plane.transformedFS_kahler
#print axioms KAWA.Plane.projectiveDiffeomorph
#print axioms KAWA.Plane.projectiveDiffeomorph_apply
#print axioms KAWA.Plane.biholoPull_fubiniStudy
#print axioms KAWA.Plane.biholoPull_fubiniStudy_class
#print axioms KAWA.Plane.adaptedBlowdownForm
#print axioms KAWA.Plane.adaptedLineForm
#print axioms KAWA.Plane.adaptedBlowdownForm_eval
#print axioms KAWA.Plane.adaptedLineForm_eval
#print axioms KAWA.Plane.adaptedBlowdownForm_class
#print axioms KAWA.Plane.adaptedLineForm_class
#print axioms KAWA.Plane.adaptedBlowdownForm_exceptional
#print axioms KAWA.Plane.adaptedBlowdownForm_line

end KAWA.Plane
