module

public import LeanGeometry.Geometry.Complex.ClosedForms
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The standard atlas of the Riemann sphere

Tosatti, KAWA Example 3.12, pp. 23–24. Use the compact Hausdorff space
`OnePoint ℂ` and its two affine coordinates. The transition on their overlap
is reciprocal in both directions.
-/

public section
noncomputable section
namespace KAWA.Sphere
open Filter Set
open scoped Manifold ContDiff Topology
local notation "V" => (Fin 1 → ℂ)
local notation "P" => OnePoint ℂ

/-- Reciprocal in homogeneous coordinates, viewed from the second affine patch. -/
@[expose] def atInfinity (w : ℂ) : P := if w = 0 then OnePoint.infty else ↑w⁻¹

theorem continuous_atInfinity : Continuous atInfinity := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h : w = 0
  · subst w
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      show atInfinity 0 = OnePoint.infty by simp [atInfinity]]
    have hc : Tendsto ((↑) : ℂ → P) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    apply (hc.comp tendsto_inv₀_nhdsNE_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ite_eq_right (show z ≠ 0 from hz)).symm
  · refine (OnePoint.continuous_coe.continuousAt.comp
      (continuousAt_inv₀ h)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds h] with z hz
    exact ite_eq_right hz

theorem extV (v : V) : (fun _ : Fin 1 ↦ v 0) = v :=
  funext fun i ↦ congrArg v (Subsingleton.elim 0 i)

/-- Standard affine coordinate [z:1]. -/
@[expose] def finiteChart : OpenPartialHomeomorph P V where
  toFun x := fun _ ↦ x.elim 0 id
  invFun z := ↑(z 0)
  source := {OnePoint.infty}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := OnePoint.coe_ne_infty (z 0)
  left_inv' := by
    intro x hx
    cases x with
    | infty => exact (hx rfl).elim
    | coe x => rfl
  right_inv' z _ := extV z
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    cases x with
    | infty => exact (hx rfl).elim
    | coe z =>
      apply ContinuousAt.continuousWithinAt
      apply OnePoint.continuousAt_coe.mpr
      exact (continuous_pi fun _ ↦ continuous_id).continuousAt
  continuousOn_invFun := (OnePoint.continuous_coe.comp (continuous_apply (0 : Fin 1))).continuousOn

/-- Reciprocal affine coordinate [1:w], sending infinity to zero. -/
@[expose] def reciprocalChart : OpenPartialHomeomorph P V where
  toFun x := fun _ ↦ x.elim 0 Inv.inv
  invFun z := atInfinity (z 0)
  source := {((0 : ℂ) : P)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by
    change atInfinity (z 0) ≠ ((0 : ℂ) : P)
    by_cases h : z 0 = 0 <;> simp [atInfinity, h]
  left_inv' := by
    intro x hx
    cases x with
    | infty => exact ite_eq_left rfl
    | coe z =>
      have h : z ≠ 0 := fun h ↦ hx (congrArg OnePoint.some h)
      change atInfinity z⁻¹ = ↑z
      rw [atInfinity, ite_eq_right (inv_ne_zero h), inv_inv]
  right_inv' := by
    intro z _
    change (fun _ : Fin 1 ↦ (atInfinity (z 0)).elim 0 Inv.inv) = z
    refine Eq.trans ?_ (extV z)
    by_cases h : z 0 = 0 <;> simp [atInfinity, h]
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    cases x with
    | infty =>
      apply OnePoint.continuousAt_infty'.mpr
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_pi_nhds.mpr fun _ ↦ tendsto_inv₀_cobounded
    | coe z =>
      apply OnePoint.continuousAt_coe.mpr
      have h : z ≠ 0 := fun h ↦ hx (congrArg OnePoint.some h)
      exact continuousAt_pi.mpr fun _ ↦ continuousAt_inv₀ h
  continuousOn_invFun := (continuous_atInfinity.comp (continuous_apply (0 : Fin 1))).continuousOn

instance instCharted : ChartedSpace V P where
  atlas := {finiteChart, reciprocalChart}
  chartAt x := x.elim reciprocalChart (fun _ ↦ finiteChart)
  mem_chart_source := by
    intro x
    cases x with
    | infty => exact OnePoint.infty_ne_coe _
    | coe z => exact OnePoint.coe_ne_infty z
  chart_mem_atlas := by
    intro x
    cases x with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl

/-- First chart as a member of the atlas. -/
@[expose] def finite : Chart 1 P := ⟨finiteChart, Or.inl rfl⟩

/-- Second chart as a member of the atlas. -/
@[expose] def reciprocal : Chart 1 P := ⟨reciprocalChart, Or.inr rfl⟩

theorem finite_source : finite.val.source = {OnePoint.infty}ᶜ := rfl

theorem finite_symm (z : V) : finite.val.symm z = ↑(z 0) := rfl

theorem finite_at_zero : achart V ((0 : ℂ) : P) = finite := rfl

theorem chart_cases (e : Chart 1 P) : e = finite ∨ e = reciprocal :=
  Or.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h) e.property

theorem target_eq (e : Chart 1 P) : e.val.target = univ := by
  rcases chart_cases e with rfl|rfl <;> rfl

/-- Both transition maps are given by inversion off zero. -/
theorem transition (e f : Chart 1 P) (z : V) (h : e.val.symm z ∈ f.val.source) :
    f.val ∘ e.val.symm = id ∨
    (z 0 ≠ 0 ∧ f.val ∘ e.val.symm = fun x _ ↦ (x 0)⁻¹) := by
  by_cases he : e = f
  · subst f
    exact Or.inl (funext fun x ↦ e.val.right_inv (by rw [target_eq]; exact mem_univ x))
  right
  rcases chart_cases e with rfl|rfl <;> rcases chart_cases f with rfl|rfl
  · exact (he rfl).elim
  · exact ⟨fun hh ↦ h (congrArg OnePoint.some hh), rfl⟩
  · constructor
    · intro hh
      apply h
      change atInfinity (z 0) = OnePoint.infty
      simp [atInfinity, hh]
    · funext x i
      change (atInfinity (x 0)).elim 0 id = (x 0)⁻¹
      by_cases hx : x 0 = 0 <;> simp [atInfinity,hx]
  · exact (he rfl).elim

instance instManifold : IsManifold 𝓘(ℂ, V) ω P := by
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℂ ω (f ∘ e.symm) z
  rcases transition ⟨e,he⟩ ⟨f,hf⟩ z hz.1.2 with h|⟨h0,h⟩
  · change f ∘ e.symm = id at h
    rw [h]
    exact contDiffAt_id
  · change f ∘ e.symm = fun x _ ↦ (x 0)⁻¹ at h
    rw [h]
    exact contDiffAt_pi.mpr fun _ ↦ (contDiffAt_apply ℂ (fun _ : Fin 1 ↦ ℂ) 0 z).inv h0

/-- Values and first derivatives of coordinate changes in the standard atlas. -/
theorem «change» (e f : Chart 1 P) (z : V) (h : e.val.symm z ∈ f.val.source) :
    (f.val (e.val.symm z) = z ∧ ∀ v, fderiv ℂ (f.val ∘ e.val.symm) z v = v) ∨
    (z 0 ≠ 0 ∧ f.val (e.val.symm z) 0 = (z 0)⁻¹ ∧
      ∀ v, (fderiv ℂ (f.val ∘ e.val.symm) z v) 0 = -(v 0) / (z 0)^2) := by
  rcases transition e f z h with he|⟨h0,he⟩
  · left
    refine ⟨congrFun he z,?_⟩
    rw [he,(hasFDerivAt_id z).fderiv]
    exact fun _ ↦ rfl
  · right
    refine ⟨h0,congrFun (congrFun he z) 0,?_⟩
    rw [he]
    have hd := (hasDerivAt_inv h0).comp_hasFDerivAt z (hasFDerivAt_apply (𝕜 := ℂ) 0 z)
    have hp := hasFDerivAt_pi.mpr (fun _ : Fin 1 ↦ hd)
    simp only [Function.comp_apply] at hp
    rw [hp.fderiv]
    intro v
    change -(z 0 ^ 2)⁻¹ * v 0 = _
    rw [div_eq_mul_inv,neg_mul,neg_mul,mul_comm]

end KAWA.Sphere
