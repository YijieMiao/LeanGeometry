module

public import RuledAtlas
public import Mathlib.Topology.LocalAtTarget
import Mathlib.Tactic.FinCases

/-!
# The blowdown and the exceptional divisor

The blowdown restricts to a homeomorphism off [0:0:1]. On the two
finite fiber charts the exceptional divisor has equation w = 0, and
the base parameters are the standard affine coordinates on ℙ¹.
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

theorem blowdown_first (z w : ℂ) :
    blowdown ((chart false false).val.symm ![z,w]) = mk ℂ ![w,w*z,1] (by simp) := rfl

theorem blowdown_second (z w : ℂ) :
    blowdown ((chart true false).val.symm ![z,w]) = mk ℂ ![w*z,w,1] (by simp) := rfl

theorem center_iff (p : R) : p = center ↔ p.rep 0 = 0 ∧ p.rep 1 = 0 := by
  constructor
  · rintro rfl
    simp only [center,← not_ne_iff,rep_ne_mk]
    simp
  rintro ⟨h₀,h₁⟩
  refine (mk_rep p).symm.trans ?_
  rw [center,mk_eq_mk_iff']
  refine ⟨p.rep 2,?_⟩
  funext i
  fin_cases i <;> simp [h₀,h₁]

theorem exceptional_iff (i : Bool) (z : V) :
    blowdown ((chart i false).val.symm z) = center ↔ z 1 = 0 := by
  rw [center_iff]
  change (mk ℂ (point i false z) _).rep 0 = 0 ∧
    (mk ℂ (point i false z) _).rep 1 = 0 ↔ _
  have h (k : Fin 3) : (mk ℂ (point i false z) (point_ne i false z)).rep k = 0 ↔
      point i false z k = 0 := not_iff_not.mp (rep_ne_mk _ _ _)
  cases i <;> rw [h,h] <;> simp [point] <;> exact Or.inl

theorem exceptional_first (z : ℂ) :
    exceptional (Sphere.reciprocal.val.symm (fun _ ↦ z)) =
      (chart false false).val.symm ![z,0] := by
  apply Subtype.ext
  apply Prod.ext
  · exact Sphere.reciprocal_homogeneous (fun _ ↦ z)
  · exact ((exceptional_iff false ![z,0]).mpr rfl).symm

theorem exceptional_second (z : ℂ) :
    exceptional (Sphere.finite.val.symm (fun _ ↦ z)) =
      (chart true false).val.symm ![z,0] := by
  apply Subtype.ext
  apply Prod.ext
  · exact Sphere.finite_homogeneous (fun _ ↦ z)
  · exact ((exceptional_iff true ![z,0]).mpr rfl).symm

theorem trunc_ne (p : R) (hp : p ≠ center) : ![p.rep 0,p.rep 1] ≠ 0 := by
  intro h
  exact hp ((center_iff _).mpr ⟨congrFun h 0,congrFun h 1⟩)

theorem blowdown_surjective : Function.Surjective blowdown := by
  intro p
  by_cases h : p = center
  · subst p
    exact ⟨exceptional OnePoint.infty,rfl⟩
  refine ⟨⟨(mk ℂ _ (trunc_ne p h),p),?_⟩,rfl⟩
  have hi := (incident_mk_iff _ _ (trunc_ne p h) p.rep_ne_zero).mpr (mul_comm _ _)
  rwa [mk_rep] at hi

theorem base_off_center (x : Surface) (h : blowdown x ≠ center) :
    base x = mk ℂ ![(blowdown x).rep 0,(blowdown x).rep 1] (trunc_ne _ h) := by
  have he : (base x).rep 0 * (blowdown x).rep 1 =
      (base x).rep 1 * (blowdown x).rep 0 := x.property
  refine (mk_rep (base x)).symm.trans ?_
  rw [mk_eq_mk_iff']
  by_cases hx : (blowdown x).rep 0 = 0
  · have hy : (blowdown x).rep 1 ≠ 0 :=
      fun hy ↦ h ((center_iff _).mpr ⟨hx,hy⟩)
    refine ⟨(base x).rep 1 / (blowdown x).rep 1,?_⟩
    ext i : 1
    fin_cases i
    · change _ * (blowdown x).rep 0 = (base x).rep 0
      rw [div_mul_eq_mul_div, div_eq_iff hy, he]
    · exact div_mul_cancel₀ _ hy
  refine ⟨(base x).rep 0 / (blowdown x).rep 0,?_⟩
  ext i : 1
  fin_cases i
  · exact div_mul_cancel₀ _ hx
  · change _ * (blowdown x).rep 1 = (base x).rep 1
    rw [div_mul_eq_mul_div, div_eq_iff hx, he]

theorem blowdown_injective_off_center (x y : Surface) (hx : blowdown x ≠ center)
    (he : blowdown x = blowdown y) : x = y := by
  have hy : blowdown y ≠ center := he ▸ hx
  apply Subtype.ext
  refine Prod.ext (show base x = base y from ?_) he
  rw [base_off_center x hx, base_off_center y hy]
  congr 1
  rw [he]

/-- Away from the exceptional divisor the projection admits a unique
continuous lift from the punctured projective plane. -/
@[expose] def punctured : ↥(blowdown ⁻¹' {center}ᶜ) ≃ₜ ↥({center}ᶜ : Set R) := by
  let : T2Space R := projective_t2
  refine (Equiv.ofBijective (({center}ᶜ : Set R).restrictPreimage blowdown) ?_).toHomeomorphOfContinuousClosed
    continuous_blowdown.restrictPreimage (continuous_blowdown.isClosedMap.restrictPreimage _)
  constructor
  · intro x y h
    exact Subtype.ext (blowdown_injective_off_center _ _ x.property (congrArg Subtype.val h))
  intro y
  obtain ⟨x,hx⟩ := blowdown_surjective y.val
  refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
  exact fun he ↦ y.property (hx.symm.trans he)

theorem punctured_apply (x : ↥(blowdown ⁻¹' {center}ᶜ)) :
    (punctured x).val = blowdown x.val := rfl

end KAWA.Ruled
