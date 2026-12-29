module

public import RuledSections
import Mathlib.Tactic.FinCases

/-!
# The image of the line section

The parametrization H is exactly the inverse image of Z = 0. This
projective line misses the blowup center and the section misses E.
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

theorem hyperplane_blowdown (x : P) :
    blowdown (hyperplane x) = Projectivization.map includeLine includeLine_injective
      (Sphere.projectiveHomeomorph x) := rfl

theorem center_last_ne : center.rep 2 ≠ 0 := by
  rw [center,rep_ne_mk]
  exact one_ne_zero

theorem hyperplane_last (x : P) : (blowdown (hyperplane x)).rep 2 = 0 := by
  rw [hyperplane_blowdown]
  generalize Sphere.projectiveHomeomorph x = p
  induction p using Projectivization.ind with
  | h u hu =>
    rw [map_mk]
    exact (not_iff_not.mp (rep_ne_mk 2 _ _)).mpr rfl

theorem range_hyperplane : range hyperplane = {x | (blowdown x).rep 2 = 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact hyperplane_last y
  intro hx
  change (blowdown x).rep 2 = 0 at hx
  have h : blowdown x ≠ center := fun he ↦ center_last_ne (he ▸ hx)
  refine ⟨Sphere.projectiveHomeomorph.symm (base x),?_⟩
  apply Subtype.ext
  refine Prod.ext (Sphere.projectiveHomeomorph.apply_symm_apply _) ?_
  change blowdown (hyperplane _) = blowdown x
  rw [hyperplane_blowdown,Sphere.projectiveHomeomorph.apply_symm_apply,base_off_center x h,map_mk]
  refine Eq.trans ?_ (mk_rep (blowdown x))
  congr 1
  ext k : 1
  fin_cases k
  · rfl
  · rfl
  · exact hx.symm

theorem disjoint_sections : Disjoint (range exceptional) (range hyperplane) := by
  rw [range_exceptional,range_hyperplane,Set.disjoint_left]
  intro x h he
  exact center_last_ne ((show blowdown x = center from h) ▸ (show (blowdown x).rep 2 = 0 from he))

end KAWA.Ruled
