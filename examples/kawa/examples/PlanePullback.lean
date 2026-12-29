module

public import PlaneMetric
public import RuledForms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.FinCases

/-!
# The blowdown is holomorphic and pulls Fubini–Study back to the ambient form

The pullback equality is stated for every pair of charts whose domains
contain the relevant points. It includes the exceptional divisor, where
the derivative of the blowdown has a nontrivial kernel.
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

open IsManifold
local notation "S" => Ruled.Surface

/-- Expression of the blowdown in the plane chart with the same pivot. -/
@[expose] def project (i j : Bool) (z : V) : V :=
  if j then z else if i then ![z 1 * z 0,z 1] else ![z 1,z 1 * z 0]

theorem project_smooth (i j : Bool) : ContDiff ℂ ω (project i j) := by
  apply contDiff_pi.mpr
  intro k
  cases i <;> cases j <;> fin_cases k <;> simp [project] <;> fun_prop

theorem project_lift (i j : Bool) (z : V) :
    lift (Ruled.slot i j) (project i j z) = Ruled.point i j z := by
  cases i <;> cases j <;> simp [project,lift,Ruled.slot,Ruled.point]

theorem project_symm (i j : Bool) (z : V) :
    Ruled.blowdown ((Ruled.chart i j).val.symm z) =
      (chart (Ruled.slot i j)).val.symm (project i j z) := by
  rw [chart_symm,Ruled.chart_symm]
  exact congrArg (fun v : {x : W // x ≠ 0} ↦ mk' ℂ v)
    (Subtype.ext (project_lift i j z).symm)

theorem blowdown_contMDiff : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω Ruled.blowdown := by
  intro x
  obtain ⟨i,j,hx⟩ := Ruled.cover x
  let e := Ruled.chart i j
  let f := chart (Ruled.slot i j)
  have he := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) e.property
  have hf := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) f.property
  have hz : project i j (e.val x) ∈ f.val.target := by rw [target_eq];trivial
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hf hz).comp x
    ((contMDiffAt_iff_contDiffAt.mpr (project_smooth i j).contDiffAt).comp x
      (contMDiffAt_of_mem_maximalAtlas he hx))).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.mem_nhds hx] with y hy
  exact (congrArg Ruled.blowdown (e.val.left_inv hy).symm).trans (project_symm i j _)

theorem project_weight (i j : Bool) :
    Ruled.ambientD true ∘ project i j = Ruled.ambientD j := by
  funext z
  cases i <;> cases j <;> simp [project,Ruled.ambientD,Ruled.baseD] <;> ring

theorem project_pullback (i j : Bool) (z u v : V) (f : Chart 2 Space) :
    Ruled.ambientForm.val (Ruled.chart i j) z ![u,v] =
      fubiniStudy.val f (project i j z)
        ![fderiv ℂ (project i j) z u,fderiv ℂ (project i j) z v] := by
  have he : Real.log ∘ Ruled.ambientD j =
      (Real.log ∘ Ruled.ambientD true) ∘ project i j := by
    rw [Function.comp_assoc,project_weight]
  rw [Ruled.ambientForm_apply,Ruled.fiberIndex_chart,he,fubiniStudy_local]
  exact extDeriv_dC_comp_complex
    ((Ruled.log_ambientD_smooth true _).of_le (by simp))
    ((project_smooth i j).contDiffAt.of_le (by simp)) u v

/-- Coordinate-free choice of the two charts in the pullback test. -/
theorem blowdown_pullback (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) (u v : V) :
    Ruled.ambientForm.val e z ![u,v] =
      fubiniStudy.val f (f.val (Ruled.blowdown (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z v] := by
  obtain ⟨i,j,rfl⟩ := Ruled.chart_cases e
  let g := chart (Ruled.slot i j)
  have hg : project i j z ∈ g.val.target := by rw [target_eq];trivial
  rw [project_symm] at h
  have ht : f.val ∘ Ruled.blowdown ∘ (Ruled.chart i j).val.symm =
       (f.val ∘ g.val.symm) ∘ project i j :=
    funext fun y ↦ congrArg f.val (project_symm i j y)
  rw [project_pullback i j z u v g,fubiniStudy.property.2.2 g f _ hg h,
    project_symm,ht,fderiv_comp z ((chart_change_contDiffAt g f hg h).differentiableAt (by simp))
      ((project_smooth i j).differentiable (by simp) z)]
  rfl

end KAWA.Plane
