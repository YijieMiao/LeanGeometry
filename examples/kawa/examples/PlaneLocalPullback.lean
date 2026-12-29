module

public import PlanePullback
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Tactic.FinCases

/-!
# Pullback along the blowdown in arbitrary affine charts

Each affine chart on the incidence surface maps into a single target chart.
This permits use of the ordinary chain rule for pullback across all overlaps.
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

open Matrix

@[expose] def localMap (e : Chart 2 S) (f : Chart 2 Space) : V → V :=
  f.val ∘ Ruled.blowdown ∘ e.val.symm

theorem localMap_project (i j : Bool) :
    localMap (Ruled.chart i j) (chart (Ruled.slot i j)) = project i j := by
  funext z
  simp only [localMap,Function.comp_apply,project_symm]
  exact OpenPartialHomeomorph.right_inv _ (by rw [target_eq];trivial)

theorem exists_adapted (e : Chart 2 S) :
    ∃ f : Chart 2 Space, ∀ z, Ruled.blowdown (e.val.symm z) ∈ f.val.source := by
  obtain ⟨i,j,rfl⟩ := Ruled.chart_cases e
  refine ⟨chart (Ruled.slot i j),fun z ↦ ?_⟩
  rw [project_symm]
  exact OpenPartialHomeomorph.map_target _ (by rw [target_eq];trivial)

@[expose] def adapted (e : Chart 2 S) : Chart 2 Space := (exists_adapted e).choose

theorem adapted_mem (e : Chart 2 S) (z : V) :
    Ruled.blowdown (e.val.symm z) ∈ (adapted e).val.source := (exists_adapted e).choose_spec z

theorem localMap_smooth (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) :
    ContDiffAt ℂ ω (localMap e f) z := by
  obtain ⟨i,j,rfl⟩ := Ruled.chart_cases e
  rw [project_symm] at h
  have he : localMap (Ruled.chart i j) f =
      (f.val ∘ (chart (Ruled.slot i j)).val.symm) ∘ project i j :=
    funext fun y ↦ congrArg f.val (project_symm i j y)
  rw [he]
  exact (chart_change_contDiffAt _ _ (by rw [target_eq];trivial) h).comp z
    (project_smooth i j).contDiffAt

theorem localMap_derivative (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) (v : V) :
    fderiv ℂ (localMap e f) z v =
      fderiv ℂ (f.val ∘ (adapted e).val.symm) (localMap e (adapted e) z)
        (fderiv ℂ (localMap e (adapted e)) z v) := by
  let g := adapted e
  have hs (y : V) : g.val.symm (localMap e g y) = Ruled.blowdown (e.val.symm y) :=
    g.val.left_inv (adapted_mem e y)
  have hh : g.val.symm (localMap e g z) ∈ f.val.source := by rw [hs]; exact h
  have he : localMap e f = (f.val ∘ g.val.symm) ∘ localMap e g :=
    funext fun y ↦ congrArg f.val (hs y).symm
  rw [he,fderiv_comp z ((chart_change_contDiffAt g f (by rw [target_eq];trivial) hh).differentiableAt
    (by simp)) ((localMap_smooth e g z (adapted_mem e z)).differentiableAt (by simp))]
  rfl

@[expose] def blowdownRaw (p : ↥(closedForms 2 Space)) : RawForm 2 S :=
  fun e z ↦ (p.val (adapted e) (localMap e (adapted e) z)).compContinuousLinearMap
    (fderiv ℝ (localMap e (adapted e)) z)

theorem blowdownRaw_smooth (p : ↥(closedForms 2 Space)) (e : Chart 2 S) (z : V) :
    ContDiffAt ℝ ∞ (blowdownRaw p e) z ∧ extDeriv (blowdownRaw p e) z = 0 := by
  let g := adapted e
  let F := localMap e g
  have hs : ContDiffAt ℝ ∞ F z :=
    ((localMap_smooth e g z (adapted_mem e z)).of_le (by simp)).restrict_scalars ℝ
  obtain ⟨hp,hd,_⟩ := p.property.2.1 g (F z) (by rw [target_eq];trivial)
  constructor
  · have ht : ContDiffAt ℝ ∞
        (ContinuousAlternatingMap.compContinuousLinearMapCLM :
          (V →L[ℝ] V) → Λ₂ →L[ℝ] Λ₂) (fderiv ℝ F z) :=
      (ContinuousAlternatingMap.cpolynomialAt_compContinuousLinearMapCLM _).contDiffAt
    exact (ht.comp z (hs.fderiv_right (m := ∞) (by simp))).clm_apply (hp.comp z hs)
  have hr := extDeriv_pullback (f := F) (𝕜 := ℝ) («ω» := p.val g) (x := z)
    (hp.differentiableAt (by simp)) hs (by simp)
  rw [hd] at hr
  refine hr.trans ?_
  ext v
  rfl

theorem blowdownRaw_eval (p : ↥(closedForms 2 Space)) (e : Chart 2 S) (f : Chart 2 Space) (z : V)
    (h : Ruled.blowdown (e.val.symm z) ∈ f.val.source) (u v : V) :
    blowdownRaw p e z ![u,v] =
      p.val f (localMap e f z) ![fderiv ℂ (localMap e f) z u,fderiv ℂ (localMap e f) z v] := by
  let g := adapted e
  have hs : g.val.symm (localMap e g z) = Ruled.blowdown (e.val.symm z) :=
    g.val.left_inv (adapted_mem e z)
  have hh : g.val.symm (localMap e g z) ∈ f.val.source := by rw [hs];exact h
  have hd := (localMap_smooth e g z (adapted_mem e z)).differentiableAt (by simp)
  have he : blowdownRaw p e z ![u,v] = p.val g (localMap e g z)
      ![fderiv ℂ (localMap e g) z u,fderiv ℂ (localMap e g) z v] := by
    rw [blowdownRaw,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hd.fderiv_restrictScalars ℝ]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  rw [he,p.property.2.2 g f _ (by rw [target_eq];trivial) hh,hs,
    localMap_derivative e f z h,localMap_derivative e f z h]
  rfl

theorem blowdownRaw_hermitian (p : ↥(closedForms 2 Space)) (e : Chart 2 S) (z : V) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian ∧
      ∀ u v : V, blowdownRaw p e z ![u,v] = 2 * (star u ⬝ᵥ (A *ᵥ v)).im := by
  let g := adapted e
  let F := localMap e g
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  have hJ : ∀ v : V, J *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _
  obtain ⟨A,hA,ha⟩ := (p.property.2.1 g (F z) (by rw [target_eq];trivial)).2.2
  refine ⟨Jᴴ * A * J,?_,?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hA.eq,Matrix.mul_assoc]
  intro u v
  rw [blowdownRaw_eval p e g z (adapted_mem e z),ha,
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec (star u) Jᴴ,← star_mulVec,hJ,hJ]

end KAWA.Plane
