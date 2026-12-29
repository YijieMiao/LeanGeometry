module

public import PlaneLocalPullback
public import PlaneLine
import Mathlib.Tactic.FinCases

/-!
# Pullback of arbitrary closed forms on the plane

The equality on every overlap uses a common target chart and the real
exterior-derivative pullback formula. Neither positivity nor constant
rank of the map is required. Restriction to the coordinate line is
realized through the strict transform on the blowup.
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

theorem blowdownRaw_mem (p : ↥(closedForms 2 Space)) : blowdownRaw p ∈ closedForms 2 S := by
  refine ⟨fun e z h ↦ (h (by rw [Ruled.target_eq];trivial)).elim,?_,?_⟩
  · intro e z _
    obtain ⟨hs,hd⟩ := blowdownRaw_smooth p e z
    exact ⟨hs,hd,blowdownRaw_hermitian p e z⟩
  intro e d z hz h u v
  let f := adapted e
  have he : Ruled.blowdown (e.val.symm z) ∈ f.val.source := adapted_mem e z
  have hd : Ruled.blowdown (d.val.symm (d.val (e.val.symm z))) ∈ f.val.source := by
    rw [d.val.left_inv h]
    exact he
  have ht : localMap e f =ᶠ[𝓝 z] localMap d f ∘ (d.val ∘ e.val.symm) := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (d.val.open_source.eventually_mem h)] with y hy
    simp only [localMap,Function.comp_apply,d.val.left_inv hy]
  have ha := ht.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z ((localMap_smooth d f _ hd).differentiableAt (by simp))
    ((chart_change_contDiffAt e d hz h).differentiableAt (by simp))] at ha
  rw [blowdownRaw_eval p e f z he,blowdownRaw_eval p d f _ hd,ha,ht.eq_of_nhds]
  rfl

@[expose] def blowdownForm : ↥(closedForms 2 Space) →ₗ[ℝ] ↥(closedForms 2 S) where
  toFun p := ⟨blowdownRaw p,blowdownRaw_mem p⟩
  map_add' _ _ := by apply Subtype.ext; funext e z; ext v; rfl
  map_smul' _ _ := by apply Subtype.ext; funext e z; ext v; rfl

theorem blowdownForm_eval (p : ↥(closedForms 2 Space)) (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) (u v : V) :
    (blowdownForm p).val e z ![u,v] =
      p.val f (f.val (Ruled.blowdown (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ Ruled.blowdown ∘ e.val.symm) z v] := blowdownRaw_eval p e f z h u v

theorem blowdownForm_project (p : ↥(closedForms 2 Space)) (i j : Bool) (z u v : V) :
    (blowdownForm p).val (Ruled.chart i j) z ![u,v] =
      p.val (chart (Ruled.slot i j)) (project i j z)
        ![fderiv ℂ (project i j) z u,fderiv ℂ (project i j) z v] := by
  rw [← localMap_project]
  refine blowdownRaw_eval p _ _ _ ?_ u v
  rw [project_symm]
  exact OpenPartialHomeomorph.map_target _ (by rw [target_eq];trivial)

theorem blowdownForm_true (p : ↥(closedForms 2 Space)) (i : Bool) (z : V) :
    (blowdownForm p).val (Ruled.chart i true) z = p.val (chart (Ruled.slot i true)) z := by
  ext v
  have hv : v = ![v 0,v 1] := by ext k : 1; fin_cases k <;> rfl
  rw [hv,blowdownForm_project,show project i true = id from rfl,(hasFDerivAt_id z).fderiv]
  rfl

theorem metricMatrix_blowdownForm (p : ↥(closedForms 2 Space)) (z : V) :
    metricMatrix (blowdownForm p) (Ruled.chart false true) z = metricMatrix p (chart 0) z := by
  rw [metricMatrix,blowdownForm_true]
  rfl

theorem blowdownForm_fubiniStudy : blowdownForm fubiniStudy = Ruled.ambientForm := by
  apply Subtype.ext
  funext e z
  ext v
  have hv : v = ![v 0,v 1] := by ext k : 1; fin_cases k <;> rfl
  rw [hv,blowdownForm_eval _ _ _ _ (adapted_mem e z),blowdown_pullback _ _ _ (adapted_mem e z)]

@[expose] def lineForm : ↥(closedForms 2 Space) →ₗ[ℝ] ↥(closedForms 1 P) :=
  (Ruled.restrictForm true).comp blowdownForm

theorem lineForm_eval (p : ↥(closedForms 2 Space)) (e : Chart 1 P) (f : Chart 2 Space)
    (z : U) (h : line (e.val.symm z) ∈ f.val.source) (u v : U) :
    (lineForm p).val e z ![u,v] =
      p.val f (f.val (line (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ line ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ line ∘ e.val.symm) z v] := by
  let g := chart (Ruled.slot (Ruled.sphereIndex e) true)
  have he : ∀ y, line (e.val.symm y) = g.val.symm (Ruled.axis y) :=
    fun y ↦ by rw [line_symm,Ruled.axis_apply]
  have hz : Ruled.axis z ∈ g.val.target := by rw [target_eq];trivial
  rw [he] at h
  have ht : f.val ∘ line ∘ e.val.symm = (f.val ∘ g.val.symm) ∘ Ruled.axis :=
    funext fun y ↦ congrArg f.val (he y)
  rw [lineForm,LinearMap.comp_apply,Ruled.restrictForm_eval,blowdownForm_true,he,ht,
    fderiv_comp z ((chart_change_contDiffAt g f hz h).differentiableAt (by simp))
    Ruled.axis.differentiableAt,Ruled.axis.fderiv]
  exact p.property.2.2 g f _ hz h (Ruled.axis u) (Ruled.axis v)

theorem lineForm_fubiniStudy : lineForm fubiniStudy = Sphere.fubiniStudy := by
  rw [lineForm,LinearMap.comp_apply,blowdownForm_fubiniStudy]
  simp

end KAWA.Plane
