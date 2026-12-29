module

public import PlanePullback
public import RuledRestriction
public import RuledSectionImage
import Mathlib.Tactic.FinCases

/-!
# Normalization on the line at infinity

The map [A:B] ↦ [A:B:0] is a holomorphic embedding, with image exactly
the hyperplane Z = 0. Its pullback of the plane Fubini–Study form is
the Fubini–Study form of the projective line, with no change of scale.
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

@[expose] def line : P → Space := Ruled.blowdown ∘ Ruled.hyperplane

theorem line_projective (x : P) :
    line x = Projectivization.map Ruled.includeLine Ruled.includeLine_injective
      (Sphere.projectiveHomeomorph x) := rfl

theorem line_contMDiff : ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,V) ω line :=
  blowdown_contMDiff.comp (Ruled.sectionMap_contMDiff true)

theorem line_embedding : Topology.IsClosedEmbedding line := by
  apply line_contMDiff.continuous.isClosedEmbedding
  exact (Projectivization.map_injective Ruled.includeLine Ruled.includeLine_injective).comp
    Sphere.projectiveHomeomorph.injective

theorem range_line : range line = {p | p.rep 2 = 0} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact Ruled.hyperplane_last x
  intro hp
  obtain ⟨y,rfl⟩ := Ruled.blowdown_surjective p
  obtain ⟨x,rfl⟩ := (show y ∈ range Ruled.hyperplane by rw [Ruled.range_hyperplane]; exact hp)
  exact ⟨x,rfl⟩

theorem line_symm (e : Chart 1 P) (z : U) :
    line (e.val.symm z) = (chart (Ruled.slot (Ruled.sphereIndex e) true)).val.symm ![z 0,0] := by
  change Ruled.blowdown (Ruled.sectionMap true (e.val.symm z)) = _
  rw [Ruled.sectionMap_symm,project_symm,Ruled.axis_apply]
  rfl

theorem line_pullback (e : Chart 1 P) (f : Chart 2 Space) (z : U)
    (h : line (e.val.symm z) ∈ f.val.source) (u v : U) :
    Sphere.fubiniStudy.val e z ![u,v] =
      fubiniStudy.val f (f.val (line (e.val.symm z)))
        ![fderiv ℂ (f.val ∘ line ∘ e.val.symm) z u,
          fderiv ℂ (f.val ∘ line ∘ e.val.symm) z v] := by
  let g := chart (Ruled.slot (Ruled.sphereIndex e) true)
  have he : ∀ y, line (e.val.symm y) = g.val.symm (Ruled.axis y) :=
    fun y ↦ by rw [line_symm,Ruled.axis_apply]
  have hz : Ruled.axis z ∈ g.val.target := by rw [target_eq];trivial
  rw [he] at h
  have ht : f.val ∘ line ∘ e.val.symm = (f.val ∘ g.val.symm) ∘ Ruled.axis :=
    funext fun y ↦ congrArg f.val (he y)
  have ha : Ruled.restrictForm true Ruled.ambientForm = Sphere.fubiniStudy := by simp
  rw [← ha,Ruled.restrictForm_eval,project_pullback _ _ _ _ _ g]
  have hp (i : Bool) : project i true = id := rfl
  rw [hp,(hasFDerivAt_id _).fderiv]
  have hc := fubiniStudy.property.2.2 g f _ hz h (Ruled.axis u) (Ruled.axis v)
  rw [he,ht,fderiv_comp z ((chart_change_contDiffAt g f hz h).differentiableAt (by simp))
    Ruled.axis.differentiableAt,Ruled.axis.fderiv]
  exact hc

end KAWA.Plane
