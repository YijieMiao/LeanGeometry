module

public import PlaneAdaptedBlowdown
public import PlaneInvariance
public import PlaneFormClass
public import BiholoPullback
import Mathlib.Tactic.FinCases

/-!
# Pullbacks of arbitrary plane forms for an adapted center and line

Postcompose both maps by the same projective diffeomorphism. The
coordinate evaluation laws use the actual composed maps. For the plane
Fubini–Study form, the two resulting classes agree with those obtained
in standard coordinates.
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


@[expose] def projectiveDiffeomorph (F : W ≃ₗ[ℂ] W) :
    Diffeomorph 𝓘(ℂ,V) 𝓘(ℂ,V) Space Space ω where
  toEquiv := (automorphism F).toEquiv
  contMDiff_toFun := automorphism_contMDiff F
  contMDiff_invFun := automorphism_symm_contMDiff F

theorem projectiveDiffeomorph_apply (F : W ≃ₗ[ℂ] W) (x : Space) :
    projectiveDiffeomorph F x = automorphism F x := rfl

theorem biholoPull_fubiniStudy (F : W ≃ₗ[ℂ] W) :
    biholoPull (projectiveDiffeomorph F) fubiniStudy = transformedFS F := by
  apply Subtype.ext
  funext e z
  let f := achart V (automorphism F (e.val.symm z))
  have h : automorphism F (e.val.symm z) ∈ f.val.source := mem_chart_source _ _
  ext v
  have hv : v = ![v 0,v 1] := by ext k : 1; fin_cases k <;> rfl
  rw [hv,transformedFS_pullback F e f z h]
  exact biholoPull_eval _ _ _ f (by rw [target_eq];trivial) h _ _

theorem biholoPull_fubiniStudy_class (F : W ≃ₗ[ℂ] W) :
    classOf 2 Space (biholoPull (projectiveDiffeomorph F) fubiniStudy) =
      classOf 2 Space fubiniStudy := by
  rw [biholoPull_fubiniStudy,transformedFS_class]

variable (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0)

@[expose] def adaptedBlowdownForm (a : ↥(closedForms 2 Space)) : ↥(closedForms 2 S) :=
  blowdownForm (biholoPull (projectiveDiffeomorph (adapt p ℓ h)) a)

@[expose] def adaptedLineForm (a : ↥(closedForms 2 Space)) : ↥(closedForms 1 P) :=
  lineForm (biholoPull (projectiveDiffeomorph (adapt p ℓ h)) a)

theorem adaptedBlowdownForm_eval (a : ↥(closedForms 2 Space)) (e : Chart 2 S) (f : Chart 2 Space)
    (z : V) (hz : adaptedBlowdown p ℓ h (e.val.symm z) ∈ f.val.source) (u v : V) :
    (adaptedBlowdownForm p ℓ h a).val e z ![u,v] =
      a.val f (f.val (adaptedBlowdown p ℓ h (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ adaptedBlowdown p ℓ h ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ adaptedBlowdown p ℓ h ∘ e.val.symm) z v] := by
  let F := adapt p ℓ h
  let g := adapted e
  have hg (y : V) : Ruled.blowdown (e.val.symm y) ∈ g.val.source := adapted_mem e y
  have ht : f.val ∘ adaptedBlowdown p ℓ h ∘ e.val.symm =
      (f.val ∘ automorphism F ∘ g.val.symm) ∘ localMap e g := by
    funext y
    simp only [localMap,Function.comp_apply,g.val.left_inv (hg y)]
    rfl
  have hx : automorphism F (g.val.symm (localMap e g z)) ∈ f.val.source := by
    simp only [localMap,Function.comp_apply,g.val.left_inv (hg z)]
    exact hz
  change (blowdownRaw (biholoPull (projectiveDiffeomorph F) a)) e z ![u,v] = _
  rw [blowdownRaw_eval _ e g z (hg z),
    biholoPull_eval _ _ g f (by rw [target_eq];trivial) hx,ht,
    fderiv_comp z ((transform_smooth F g f _ hx).differentiableAt (by simp))
      ((localMap_smooth e g z (hg z)).differentiableAt (by simp))]
  simp only [projectiveDiffeomorph_apply,localMap,Function.comp_apply,g.val.left_inv (hg z)]
  rfl

theorem adaptedLineForm_eval (a : ↥(closedForms 2 Space)) (e : Chart 1 P) (f : Chart 2 Space)
    (z : U) (hz : automorphism (adapt p ℓ h) (line (e.val.symm z)) ∈ f.val.source) (u v : U) :
    (adaptedLineForm p ℓ h a).val e z ![u,v] =
      a.val f (f.val (automorphism (adapt p ℓ h) (line (e.val.symm z))))
        ![fderiv ℂ (f.val ∘ automorphism (adapt p ℓ h) ∘ line ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ automorphism (adapt p ℓ h) ∘ line ∘ e.val.symm) z v] := by
  let F := adapt p ℓ h
  let g := chart (Ruled.slot (Ruled.sphereIndex e) true)
  have he : ∀ y, line (e.val.symm y) = g.val.symm (Ruled.axis y) :=
    fun y ↦ by rw [line_symm,Ruled.axis_apply]
  have ht : f.val ∘ automorphism F ∘ line ∘ e.val.symm =
      (f.val ∘ automorphism F ∘ g.val.symm) ∘ Ruled.axis :=
    funext fun y ↦ congrArg (f.val ∘ automorphism F) (he y)
  rw [he] at hz
  have hx : automorphism F (g.val.symm (Ruled.axis z)) ∈ f.val.source := hz
  rw [adaptedLineForm,lineForm,LinearMap.comp_apply,Ruled.restrictForm_eval,blowdownForm_true]
  change (biholoPull (projectiveDiffeomorph F) a).val g (Ruled.axis z)
    ![Ruled.axis u,Ruled.axis v] = _
  rw [biholoPull_eval _ _ g f (by rw [target_eq];trivial) hx,he,ht,
    fderiv_comp z ((transform_smooth F g f _ hx).differentiableAt (by simp))
      Ruled.axis.differentiableAt,Ruled.axis.fderiv]
  rfl

theorem adaptedBlowdownForm_class :
    classOf 2 S (adaptedBlowdownForm p ℓ h fubiniStudy) = classOf 2 S Ruled.ambientForm := by
  rw [adaptedBlowdownForm,← blowdownClass_apply,biholoPull_fubiniStudy_class,
    blowdownClass_fubiniStudy]

theorem adaptedLineForm_class :
    classOf 1 P (adaptedLineForm p ℓ h fubiniStudy) = classOf 1 P Sphere.fubiniStudy := by
  rw [adaptedLineForm,← lineClass_apply,biholoPull_fubiniStudy_class,lineClass_fubiniStudy]

theorem adaptedBlowdownForm_exceptional (a : ↥(closedForms 2 Space)) :
    Ruled.restrictForm false (adaptedBlowdownForm p ℓ h a) = 0 :=
  exceptional_pullback _

theorem adaptedBlowdownForm_line (a : ↥(closedForms 2 Space)) :
    Ruled.restrictForm true (adaptedBlowdownForm p ℓ h a) = adaptedLineForm p ℓ h a := rfl

end KAWA.Plane
