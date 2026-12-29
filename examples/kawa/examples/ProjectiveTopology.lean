module

public import ProjectiveAtlas
public import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Tactic.FinCases

/-!
# The standard atlas agrees with the projective quotient

The identification in KAWA Example 3.12 uses the actual quotient topology
on the projectivization of ℂ². The two charts invert the standard sections
[z:1] and [1:w]. This proves compatibility of the topology with the model.
-/

public section
noncomputable section
namespace KAWA.Sphere
open Filter Set
open scoped LinearAlgebra.Projectivization Topology
local notation "V" => (Fin 1 → ℂ)
local notation "P" => OnePoint ℂ
local notation "Q" => ℙ ℂ (Fin 2 → ℂ)
local notation "D" => {v : Fin 2 → ℂ // v ≠ 0}

theorem finite_homogeneous (z : V) :
    OnePoint.equivProjectivization ℂ (finite.val.symm z) =
    Projectivization.mk ℂ ![z 0,1] (by simp) := rfl

theorem reciprocal_homogeneous (z : V) :
    OnePoint.equivProjectivization ℂ (reciprocal.val.symm z) =
    Projectivization.mk ℂ ![1,z 0] (by simp) := by
  apply (OnePoint.equivProjectivization ℂ).symm.injective
  rw [Equiv.symm_apply_apply, OnePoint.equivProjectivization_symm_apply_mk]
  change atInfinity (z 0) = _
  simp [atInfinity]

private theorem continuous_projective_chart (e : Chart 1 P) :
    Continuous (OnePoint.equivProjectivization ℂ ∘ e.val.symm) := by
  rcases chart_cases e with rfl|rfl
  · change Continuous (fun z : V ↦ OnePoint.equivProjectivization ℂ (finite.val.symm z))
    simp_rw [finite_homogeneous]
    apply Projectivization.continuous_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply _
    · exact continuous_const
  · change Continuous (fun z : V ↦ OnePoint.equivProjectivization ℂ (reciprocal.val.symm z))
    simp_rw [reciprocal_homogeneous]
    apply Projectivization.continuous_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_apply _

theorem continuous_projective :
    Continuous (OnePoint.equivProjectivization ℂ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := achart V x
  have h : x ∈ e.val.source := mem_chart_source _ _
  apply ((continuous_projective_chart e).continuousAt.comp
    (e.val.continuousAt h)).congr_of_eventuallyEq
  filter_upwards [e.val.open_source.mem_nhds h] with y hy
  exact congrArg _ (e.val.left_inv hy).symm

theorem continuous_projective_symm :
    Continuous (OnePoint.equivProjectivization ℂ).symm := by
  rw [Projectivization.continuous_iff, continuous_iff_continuousAt]
  intro x
  have hc (i : Fin 2) : Continuous (fun v : D ↦ v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  by_cases hx : x.val 1 = 0
  · have hx₀ : x.val 0 ≠ 0 := by
      intro h
      apply x.property
      funext i
      fin_cases i
      · exact h
      · exact hx
    have h : ContinuousAt (fun v : D ↦ (v.val 0)⁻¹ * v.val 1) x :=
      ((hc 0).continuousAt.inv₀ hx₀).mul (hc 1).continuousAt
    apply (continuous_atInfinity.continuousAt.comp h).congr_of_eventuallyEq
    filter_upwards [(hc 0).continuousAt.eventually_ne hx₀] with v hv
    change (OnePoint.equivProjectivization ℂ).symm
      (Projectivization.mk ℂ v.val v.property) = atInfinity ((v.val 0)⁻¹ * v.val 1)
    rw [OnePoint.equivProjectivization_symm_apply_mk, atInfinity, mul_inv_rev, inv_inv]
    simp [hv]
  · have h : ContinuousAt (fun v : D ↦ (v.val 1)⁻¹ * v.val 0) x :=
      ((hc 1).continuousAt.inv₀ hx).mul (hc 0).continuousAt
    apply (OnePoint.continuous_coe.continuousAt.comp h).congr_of_eventuallyEq
    filter_upwards [(hc 1).continuousAt.eventually_ne hx] with v hv
    change (OnePoint.equivProjectivization ℂ).symm
      (Projectivization.mk ℂ v.val v.property) = ↑((v.val 1)⁻¹ * v.val 0)
    rw [OnePoint.equivProjectivization_symm_apply_mk, ite_eq_right hv]

/-- ℂ ∪ {∞} with its compact topology is homeomorphic to the quotient
of the punctured affine plane by multiplication by a nonzero scalar. -/
@[expose] def projectiveHomeomorph : P ≃ₜ Q where
  toEquiv := OnePoint.equivProjectivization ℂ
  continuous_toFun := continuous_projective
  continuous_invFun := continuous_projective_symm

end KAWA.Sphere
