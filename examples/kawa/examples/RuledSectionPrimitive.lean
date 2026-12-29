module

public import RuledRestriction
public import RuledCov
import Mathlib.Tactic.FinCases

/-!
# A horizontal primitive from one vanishing section period

A zero class on one of the two projective sections gives a single smooth
potential there. Pulling its dᶜ back through the direction projection
produces a horizontal one-form compatible in the two base charts. Its
exterior derivative is the pullback of the restriction at w = 0.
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

open Filter
local notation "G" => C^∞⟮𝓘(ℝ,U), P; 𝓘(ℝ,ℝ), ℝ⟯
local notation "Cov" => V →L[ℝ] ℝ

@[expose] def sphereChart (i : Bool) : Chart 1 P := if i then Sphere.finite else Sphere.reciprocal

theorem sphereIndex_sphereChart (i : Bool) : sphereIndex (sphereChart i) = i := by
  cases i <;> simp [sphereChart]

@[expose] def dropFiber : V →L[ℂ] U :=
  ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.proj (0:Fin 2))

theorem axis_dropFiber (z : V) : axis (dropFiber z) = ![z 0,0] := axis_apply _

theorem base_sphereChart (i j : Bool) (z : V) :
    Sphere.projectiveHomeomorph ((sphereChart i).val.symm (dropFiber z)) =
    base ((chart i j).val.symm z) := by
  rw [← sectionMap_base j,sectionMap_symm,sphereIndex_sphereChart,axis_dropFiber]
  simp only [chart_symm,param,base]
  congr 1

@[expose] def horizontalPotential (φ : G) (i : Bool) : V → ℝ :=
  (φ ∘ (sphereChart i).val.symm) ∘ dropFiber

theorem horizontalPotential_smooth (φ : G) (i : Bool) : ContDiff ℝ ∞ (horizontalPotential φ i) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (smooth_in_chart φ (sphereChart i) (by rw [Sphere.target_eq];trivial)).comp z
    (dropFiber.restrictScalars ℝ).contDiff.contDiffAt

theorem horizontalPotential_eq (φ : G) (i j : Bool) (z : V) :
    horizontalPotential φ i z =
      φ (Sphere.projectiveHomeomorph.symm (base ((chart i j).val.symm z))) := by
  rw [← base_sphereChart,Sphere.projectiveHomeomorph.symm_apply_apply]
  rfl

theorem horizontalPotential_change (φ : G) (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) :
    horizontalPotential φ i =ᶠ[𝓝 z]
      horizontalPotential φ k ∘ ((chart k l).val ∘ (chart i j).val.symm) := by
  filter_upwards [((continuous_param i j).continuousAt (x := z)).tendsto.eventually
    ((chart k l).val.open_source.eventually_mem h)] with y hy
  simp only [Function.comp_apply]
  rw [horizontalPotential_eq φ i j,horizontalPotential_eq φ k l,
    (chart k l).val.left_inv (show (chart i j).val.symm y ∈ (chart k l).val.source from hy)]

@[expose] def horizontalCov (φ : G) (i : Bool) (z : V) : Cov :=
  singleCov.symm (dC (Fin 2) (fderiv ℝ (horizontalPotential φ i) z))

theorem horizontalCov_smooth (φ : G) (i : Bool) : ContDiff ℝ ∞ (horizontalCov φ i) := by
  have h := (horizontalPotential_smooth φ i).fderiv_right (m := ∞) (by simp)
  exact singleCov.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((dC (Fin 2)).contDiff.comp h)

theorem horizontalCov_eval (φ : G) (i : Bool) (z v : V) :
    horizontalCov φ i z v =
      (-1 / 2 : ℝ) * fderiv ℝ (horizontalPotential φ i) z (Complex.I • v) := rfl

theorem horizontalCov_change (φ : G) (i j k l : Bool) (z : V)
    (h : (chart i j).val.symm z ∈ (chart k l).val.source) (v : V) :
    horizontalCov φ i z v = horizontalCov φ k ((chart k l).val ((chart i j).val.symm z))
      (fderiv ℂ ((chart k l).val ∘ (chart i j).val.symm) z v) := by
  have hd := (transition_smooth i j k l z h).differentiableAt (by simp)
  have he := (horizontalPotential_change φ i j k l z h).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((horizontalPotential_smooth φ k).differentiable (by simp) _)
    (hd.restrictScalars ℝ),hd.fderiv_restrictScalars ℝ] at he
  rw [horizontalCov_eval,horizontalCov_eval,he,ContinuousLinearMap.comp_apply]
  rw [← map_smul (fderiv ℂ ((chart k l).val ∘ (chart i j).val.symm) z)]
  rfl

theorem horizontalCov_deriv (φ : G) (i : Bool) (z u v : V) :
    fderiv ℝ (horizontalCov φ i) z u v - fderiv ℝ (horizontalCov φ i) z v u =
      (ddC 1 P φ).val (sphereChart i) (dropFiber z) ![dropFiber u,dropFiber v] := by
  have he : singleCov ∘ horizontalCov φ i =
      fun y ↦ dC (Fin 2) (fderiv ℝ (horizontalPotential φ i) y) :=
    funext fun y ↦ singleCov.apply_symm_apply _
  rw [← singleCov_deriv ((horizontalCov_smooth φ i).differentiable (by simp) z),he,
    ddC_apply φ _ (by rw [Sphere.target_eq];trivial)]
  unfold horizontalPotential
  rw [extDeriv_dC_comp_complex
    ((smooth_in_chart φ _ (by rw [Sphere.target_eq];trivial)).of_le (by simp))
    dropFiber.contDiff.contDiffAt,dropFiber.fderiv]

theorem section_primitive (w : ↥(closedForms 2 Surface)) (j : Bool)
    (hw : classOf 1 P (restrictForm j w) = 0) :
    ∃ γ : Bool → V → V →L[ℝ] ℝ, (∀ i, ContDiff ℝ ∞ (γ i)) ∧
      (∀ i z u v, fderiv ℝ (γ i) z u v - fderiv ℝ (γ i) z v u =
        w.val (chart i j) ![z 0,0] ![![u 0,0],![v 0,0]]) ∧
      ∀ i k z, (chart i j).val.symm z ∈ (chart k j).val.source → ∀ v,
        γ i z v = γ k ((chart k j).val ((chart i j).val.symm z))
          (fderiv ℂ ((chart k j).val ∘ (chart i j).val.symm) z v) := by
  rw [← map_zero (classOf 1 P)] at hw
  obtain ⟨φ,hφ⟩ := (class_eq_iff 1 P _ _).mp hw
  rw [zero_add] at hφ
  refine ⟨horizontalCov φ,horizontalCov_smooth φ,?_,fun i k ↦ horizontalCov_change φ i j k j⟩
  intro i z u v
  rw [horizontalCov_deriv,← hφ,restrictForm_eval,sphereIndex_sphereChart,
    axis_dropFiber,axis_dropFiber,axis_dropFiber]

end KAWA.Ruled
