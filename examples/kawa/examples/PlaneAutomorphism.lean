module

public import PlaneAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.FinCases

/-!
# Complex projective automorphisms of the plane

The projectivization of an invertible homogeneous linear transformation
is a homeomorphism of the quotient and is analytic in both directions.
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

theorem inverse_projective (F : W ≃ₗ[ℂ] W) :
    Function.LeftInverse
      (Projectivization.map F.symm.toLinearMap F.symm.injective)
      (Projectivization.map F.toLinearMap F.injective) := by
  intro p
  induction p using Projectivization.ind with
  | h u hu =>
    rw [map_mk,map_mk]
    congr 1
    exact F.symm_apply_apply u

@[expose] def automorphism (F : W ≃ₗ[ℂ] W) : Space ≃ₜ Space where
  toFun := Projectivization.map F.toLinearMap F.injective
  invFun := Projectivization.map F.symm.toLinearMap F.symm.injective
  left_inv := inverse_projective F
  right_inv := inverse_projective F.symm
  continuous_toFun := continuous_map _ F.toContinuousLinearEquiv.continuous
  continuous_invFun := continuous_map _ F.symm.toContinuousLinearEquiv.continuous

theorem automorphism_mk (F : W ≃ₗ[ℂ] W) (u : W) (hu : u ≠ 0) :
    automorphism F (mk ℂ u hu) = mk ℂ (F u) (by simpa using hu) := rfl

theorem automorphism_symm (F : W ≃ₗ[ℂ] W) :
    (automorphism F).symm = automorphism F.symm := rfl

theorem transform_coords (F : W ≃ₗ[ℂ] W) (i k : Fin 3) (z : V) :
    (chart k).val (automorphism F ((chart i).val.symm z)) =
      fun m ↦ F (lift i z) (entry k m) / F (lift i z) k :=
  coords_mk _ _ _

theorem transform_overlap (F : W ≃ₗ[ℂ] W) (i k : Fin 3) (z : V) :
    automorphism F ((chart i).val.symm z) ∈ (chart k).val.source ↔
      F (lift i z) k ≠ 0 := Ruled.rep_ne_mk _ _ _

theorem transform_lift_smooth (F : W ≃ₗ[ℂ] W) (i : Fin 3) :
    ContDiff ℂ ω (fun z ↦ F (lift i z)) := by
  have hl : ContDiff ℂ ω (lift i) := contDiff_pi.mpr (lift_smooth i)
  exact F.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hl

theorem transform_smooth (F : W ≃ₗ[ℂ] W) (e f : Chart 2 Space) (z : V)
    (h : automorphism F (e.val.symm z) ∈ f.val.source) :
    ContDiffAt ℂ ω (f.val ∘ automorphism F ∘ e.val.symm) z := by
  obtain ⟨i,rfl⟩ := chart_cases e
  obtain ⟨k,rfl⟩ := chart_cases f
  have hd := contDiff_pi.mp (transform_lift_smooth F i)
  simp only [Function.comp_def,transform_coords]
  exact contDiffAt_pi.mpr fun m ↦ (hd (entry k m)).contDiffAt.div
    (hd k).contDiffAt ((transform_overlap F i k z).mp h)

theorem automorphism_contMDiff (F : W ≃ₗ[ℂ] W) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω (automorphism F) := by
  intro x
  let e := achart V x
  let f := achart V (automorphism F x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hy : automorphism F x ∈ f.val.source := mem_chart_source _ _
  have he := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) e.property
  have hf := subset_maximalAtlas (I := 𝓘(ℂ,V)) (n := ω) f.property
  have hz : automorphism F (e.val.symm (e.val x)) ∈ f.val.source := by
    rw [e.val.left_inv hx]
    exact hy
  have ht := transform_smooth F e f (e.val x) hz
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hf (f.val.map_source hz)).comp x
    ((contMDiffAt_iff_contDiffAt.mpr ht).comp x
      (contMDiffAt_of_mem_maximalAtlas he hx))).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.mem_nhds hx,
    (automorphism F).continuous.continuousAt.tendsto.eventually
      (f.val.open_source.eventually_mem hy)] with y h₁ h₂
  simp only [Function.comp_apply,e.val.left_inv h₁,f.val.left_inv h₂]

theorem automorphism_symm_contMDiff (F : W ≃ₗ[ℂ] W) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ω (automorphism F).symm :=
  automorphism_contMDiff F.symm

end KAWA.Plane
