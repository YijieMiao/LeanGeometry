module

import PlaneFormClass
import Mathlib.Util.AssertNoSorry

/-! # Arbitrary plane test forms and their pullbacks on the blowup -/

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

example (p : ↥(closedForms 2 Space)) (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) (u v : V) :
    (blowdownForm p).val e z ![u,v] =
      p.val f (f.val (Ruled.blowdown (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z v] :=
  blowdownForm_eval p e f z h u v

example (p : ↥(closedForms 2 Space)) (i : Bool) (z : V) :
    (blowdownForm p).val (Ruled.chart i true) z = p.val (chart (Ruled.slot i true)) z ∧
    metricMatrix (blowdownForm p) (Ruled.chart false true) z = metricMatrix p (chart 0) z :=
  ⟨blowdownForm_true p i z,metricMatrix_blowdownForm p z⟩

example (p : ↥(closedForms 2 Space)) (e : Chart 1 P) (f : Chart 2 Space)
    (z : U) (h : line (e.val.symm z) ∈ f.val.source) (u v : U) :
    (lineForm p).val e z ![u,v] = p.val f (f.val (line (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ line ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ line ∘ e.val.symm) z v] :=
  lineForm_eval p e f z h u v

example (p : ↥(closedForms 2 Space)) :
    Ruled.restrictForm false (blowdownForm p) = 0 ∧
    Ruled.restrictForm true (blowdownForm p) = lineForm p :=
  ⟨exceptional_pullback p,rfl⟩

example : blowdownForm fubiniStudy = Ruled.ambientForm ∧
    lineForm fubiniStudy = Sphere.fubiniStudy :=
  ⟨blowdownForm_fubiniStudy,lineForm_fubiniStudy⟩

example (φ : C^∞⟮𝓘(ℝ,V), Space; 𝓘(ℝ,ℝ), ℝ⟯) :
    ∃ ψ : C^∞⟮𝓘(ℝ,V), S; 𝓘(ℝ,ℝ), ℝ⟯,
      (∀ x, ψ x = φ (Ruled.blowdown x)) ∧
      blowdownForm (ddC 2 Space φ) = ddC 2 S ψ :=
  ⟨blowdownPotential φ,blowdownPotential_apply φ,blowdownForm_ddC φ⟩

example (p q : ↥(closedForms 2 Space)) (h : classOf 2 Space p = classOf 2 Space q) :
    classOf 2 S (blowdownForm p) = classOf 2 S (blowdownForm q) ∧
    classOf 1 P (lineForm p) = classOf 1 P (lineForm q) :=
  ⟨congrArg blowdownClass h,congrArg lineClass h⟩

example (p : ↥(closedForms 2 Space)) (h : IsKahler p) :
    classOf 1 P (lineForm p) ∈ kahlerCone 1 P :=
  lineClass_kahler (show classOf 2 Space p ∈ kahlerCone 2 Space from ⟨p,h,rfl⟩)

assert_no_sorry KAWA.Plane.localMap
assert_no_sorry KAWA.Plane.localMap_project
assert_no_sorry KAWA.Plane.exists_adapted
assert_no_sorry KAWA.Plane.adapted
assert_no_sorry KAWA.Plane.adapted_mem
assert_no_sorry KAWA.Plane.localMap_smooth
assert_no_sorry KAWA.Plane.localMap_derivative
assert_no_sorry KAWA.Plane.blowdownRaw
assert_no_sorry KAWA.Plane.blowdownRaw_smooth
assert_no_sorry KAWA.Plane.blowdownRaw_eval
assert_no_sorry KAWA.Plane.blowdownRaw_hermitian
assert_no_sorry KAWA.Plane.blowdownRaw_mem
assert_no_sorry KAWA.Plane.blowdownForm
assert_no_sorry KAWA.Plane.blowdownForm_eval
assert_no_sorry KAWA.Plane.blowdownForm_project
assert_no_sorry KAWA.Plane.blowdownForm_true
assert_no_sorry KAWA.Plane.metricMatrix_blowdownForm
assert_no_sorry KAWA.Plane.blowdownForm_fubiniStudy
assert_no_sorry KAWA.Plane.lineForm
assert_no_sorry KAWA.Plane.lineForm_eval
assert_no_sorry KAWA.Plane.lineForm_fubiniStudy
assert_no_sorry KAWA.Plane.potential_adapted
assert_no_sorry KAWA.Plane.blowdownPotential
assert_no_sorry KAWA.Plane.blowdownPotential_apply
assert_no_sorry KAWA.Plane.blowdownForm_ddC
assert_no_sorry KAWA.Plane.blowdownClass
assert_no_sorry KAWA.Plane.blowdownClass_apply
assert_no_sorry KAWA.Plane.blowdownClass_fubiniStudy
assert_no_sorry KAWA.Plane.lineClass
assert_no_sorry KAWA.Plane.lineClass_apply
assert_no_sorry KAWA.Plane.lineClass_fubiniStudy
assert_no_sorry KAWA.Plane.lineForm_kahler
assert_no_sorry KAWA.Plane.lineClass_kahler
assert_no_sorry KAWA.Plane.exceptional_pullback

#print axioms KAWA.Plane.localMap
#print axioms KAWA.Plane.localMap_project
#print axioms KAWA.Plane.exists_adapted
#print axioms KAWA.Plane.adapted
#print axioms KAWA.Plane.adapted_mem
#print axioms KAWA.Plane.localMap_smooth
#print axioms KAWA.Plane.localMap_derivative
#print axioms KAWA.Plane.blowdownRaw
#print axioms KAWA.Plane.blowdownRaw_smooth
#print axioms KAWA.Plane.blowdownRaw_eval
#print axioms KAWA.Plane.blowdownRaw_hermitian
#print axioms KAWA.Plane.blowdownRaw_mem
#print axioms KAWA.Plane.blowdownForm
#print axioms KAWA.Plane.blowdownForm_eval
#print axioms KAWA.Plane.blowdownForm_project
#print axioms KAWA.Plane.blowdownForm_true
#print axioms KAWA.Plane.metricMatrix_blowdownForm
#print axioms KAWA.Plane.blowdownForm_fubiniStudy
#print axioms KAWA.Plane.lineForm
#print axioms KAWA.Plane.lineForm_eval
#print axioms KAWA.Plane.lineForm_fubiniStudy
#print axioms KAWA.Plane.potential_adapted
#print axioms KAWA.Plane.blowdownPotential
#print axioms KAWA.Plane.blowdownPotential_apply
#print axioms KAWA.Plane.blowdownForm_ddC
#print axioms KAWA.Plane.blowdownClass
#print axioms KAWA.Plane.blowdownClass_apply
#print axioms KAWA.Plane.blowdownClass_fubiniStudy
#print axioms KAWA.Plane.lineClass
#print axioms KAWA.Plane.lineClass_apply
#print axioms KAWA.Plane.lineClass_fubiniStudy
#print axioms KAWA.Plane.lineForm_kahler
#print axioms KAWA.Plane.lineClass_kahler
#print axioms KAWA.Plane.exceptional_pullback

end KAWA.Plane
