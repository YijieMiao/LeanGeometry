module

public import PlaneAutomorphism
public import PlaneLine
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Coordinates adapted to an arbitrary point and a line missing it

For a point p and a linear functional ℓ nonvanishing at p, choose a
basis of ker ℓ and append the homogeneous representative of p. In this
basis the pair consists of [0:0:1] and the line Z = 0.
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

variable (p : Space) (ℓ : W →ₗ[ℂ] ℂ) (h : ℓ p.rep ≠ 0)

include h in
theorem line_finrank : Module.finrank ℂ (LinearMap.ker ℓ) = 2 := by
  have hn : ℓ ≠ 0 := by intro he;exact h (by rw [he];rfl)
  have he := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  simp only [Module.finrank_pi,Fintype.card_fin] at he
  exact Nat.add_right_cancel he

/-- A choice of homogeneous coordinates on the vector plane ker ℓ. -/
@[expose] def lineFrame : V ≃ₗ[ℂ] LinearMap.ker ℓ :=
  LinearEquiv.ofFinrankEq _ _ (by rw [line_finrank p ℓ h,Module.finrank_pi,Fintype.card_fin])

@[expose] def adaptLinear : W →ₗ[ℂ] W where
  toFun z := (lineFrame p ℓ h ![z 0,z 1]).val + z 2 • p.rep
  map_add' z y := by
    have he : ![(z + y) 0,(z + y) 1] = ![z 0,z 1] + ![y 0,y 1] := by
      ext i : 1
      fin_cases i <;> rfl
    rw [he,map_add,Submodule.coe_add,Pi.add_apply,add_smul,add_add_add_comm]
  map_smul' c z := by
    have he : ![(c • z) 0,(c • z) 1] = c • ![z 0,z 1] := by
      ext i : 1
      fin_cases i <;> rfl
    rw [he,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_assoc]
    simp

theorem adaptLinear_last (z : W) : ℓ (adaptLinear p ℓ h z) = z 2 * ℓ p.rep := by
  change ℓ ((lineFrame p ℓ h ![z 0,z 1]).val + z 2 • p.rep) = _
  have hn := LinearMap.mem_ker.mp (lineFrame p ℓ h ![z 0,z 1]).property
  rw [map_add,hn,zero_add,map_smul,smul_eq_mul]

theorem adaptLinear_injective : Function.Injective (adaptLinear p ℓ h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hl := adaptLinear_last p ℓ h z
  rw [hz,map_zero] at hl
  have h₂ := (mul_eq_zero.mp hl.symm).resolve_right h
  change (lineFrame p ℓ h ![z 0,z 1]).val + z 2 • p.rep = 0 at hz
  rw [h₂,zero_smul,add_zero] at hz
  have hv : ![z 0,z 1] = 0 := (map_eq_zero_iff _ (lineFrame p ℓ h).injective).mp (Subtype.ext hz)
  ext i : 1
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact h₂

/-- The linear change of homogeneous coordinates adapted to (p, ker ℓ). -/
@[expose] def adapt : W ≃ₗ[ℂ] W :=
  LinearEquiv.ofInjectiveEndo (adaptLinear p ℓ h) (adaptLinear_injective p ℓ h)

theorem adapt_last (z : W) : ℓ (adapt p ℓ h z) = z 2 * ℓ p.rep :=
  adaptLinear_last p ℓ h z

theorem adapt_vector : adapt p ℓ h ![0,0,1] = p.rep := by
  change (lineFrame p ℓ h ![0,0]).val + (1:ℂ) • p.rep = p.rep
  rw [show (![0,0] : V) = 0 by ext i : 1; fin_cases i <;> rfl,map_zero]
  simp

theorem adapt_center : automorphism (adapt p ℓ h) Ruled.center = p := by
  rw [Ruled.center,automorphism_mk]
  refine Eq.trans ?_ (mk_rep p)
  congr 1
  exact adapt_vector p ℓ h

theorem adapt_hyperplane_iff (x : Space) :
    ℓ (automorphism (adapt p ℓ h) x).rep = 0 ↔ x.rep 2 = 0 := by
  have hm : automorphism (adapt p ℓ h) x =
      mk ℂ (adapt p ℓ h x.rep) (by simpa using x.rep_ne_zero) :=
    (congrArg (automorphism (adapt p ℓ h)) (mk_rep x).symm).trans (automorphism_mk _ _ _)
  rw [hm]
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ (adapt p ℓ h x.rep)
    (by simpa using x.rep_ne_zero)
  rw [← ha,Units.smul_def,map_smul,smul_eq_mul,adapt_last]
  simp [h]

theorem adapt_line :
    range (automorphism (adapt p ℓ h) ∘ line) = {x | ℓ x.rep = 0} := by
  rw [Set.range_comp,range_line]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (adapt_hyperplane_iff p ℓ h y).mpr hy
  intro hx
  let F := automorphism (adapt p ℓ h)
  exact ⟨F.symm x,(adapt_hyperplane_iff p ℓ h _).mp
    (show ℓ (F (F.symm x)).rep = 0 by rw [F.apply_symm_apply];exact hx),F.apply_symm_apply _⟩

end KAWA.Plane
