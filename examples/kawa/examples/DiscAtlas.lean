module

public import LeanGeometry.Geometry.Complex.ClosedForms
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Group.Torsion
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Holomorphic atlas of a smooth disk quotient

KAWA Example 3.14, p. 24. The group acts freely and properly discontinuously
on the complex unit disk by holomorphic automorphisms. We use inverse
branches of the quotient map as local coordinates and prove that on
overlaps they agree locally with elements of the group.
-/

public section
noncomputable section
namespace KAWA.Disc
open Filter Set
open scoped Classical Manifold ContDiff Topology
local notation "V" => (Fin 1 → ℂ)
local notation "B" => Metric.ball (0 : ℂ) 1
abbrev Domain := ↥B
variable (Γ : Type*) [Group Γ] [MulAction Γ Domain] [ContinuousConstSMul Γ Domain]
  [ProperlyDiscontinuousSMul Γ Domain]

abbrev Surface := Quotient (MulAction.orbitRel Γ Domain)

instance domainConnected : ConnectedSpace Domain :=
  Subtype.connectedSpace (Metric.isConnected_ball (show (0 : ℝ) < 1 from zero_lt_one))

instance domainLocallyCompact : LocallyCompactSpace Domain :=
  (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).locallyCompactSpace

instance surfaceConnected : ConnectedSpace (Surface Γ) := by
  exact (Quotient.mk_surjective (s := MulAction.orbitRel Γ Domain)).connectedSpace
    continuous_quot_mk

omit [ContinuousConstSMul Γ Domain] in
/-- A torsion-free group acting properly discontinuously acts freely. -/
theorem free [IsMulTorsionFree Γ] : IsCancelSMul Γ Domain where
  right_cancel' g h x he := by
    have hx : h⁻¹ * g ∈ MulAction.stabilizer Γ x := by
      simp [MulAction.mem_stabilizer_iff, mul_smul, he]
    have ht := ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Γ) x
    by_contra hn
    have hne : h⁻¹ * g ≠ 1 := by simpa [inv_mul_eq_one, eq_comm] using hn
    apply (Set.infinite_range_of_injective (IsMulTorsionFree.pow_right_injective hne))
    exact ht.subset (by
      rintro _ ⟨i,rfl⟩
      exact (MulAction.stabilizer Γ x).pow_mem hx i)

/-- Formula for a group element in the disk coordinate. -/
@[expose] def action {G : Type*} [Group G] [MulAction G Domain] (g : G) (x : ℂ) : ℂ :=
  if h : x ∈ B then (g • (⟨x,h⟩ : Domain)).val else 0

omit [ContinuousConstSMul Γ Domain] [ProperlyDiscontinuousSMul Γ Domain] in
theorem action_apply (g : Γ) (u : Domain) : action g u.val = (g • u).val := by
  unfold action
  exact dite_eq_left u.property

omit [ContinuousConstSMul Γ Domain] [ProperlyDiscontinuousSMul Γ Domain] in
theorem action_mapsTo (g : Γ) : MapsTo (action g) B B := by
  intro z hz
  rw [action_apply Γ g (⟨z,hz⟩ : Domain)]
  exact (g • (⟨z,hz⟩ : Domain)).property

omit [ContinuousConstSMul Γ Domain] [ProperlyDiscontinuousSMul Γ Domain] in
theorem action_leftInvOn (g : Γ) : LeftInvOn (action g⁻¹) (action g) B := by
  intro z hz
  change action g⁻¹ (action g (⟨z,hz⟩ : Domain).val) = z
  rw [action_apply,action_apply,inv_smul_smul]

omit [ContinuousConstSMul Γ Domain] [ProperlyDiscontinuousSMul Γ Domain] in
theorem continuous_action (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    ContinuousConstSMul Γ Domain where
  continuous_const_smul g := by
    apply (Topology.IsInducing.subtypeVal).continuous_iff.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp (hh g).continuousOn).congr
      (action_apply Γ g)

/-- The inclusion of the disk in its one-dimensional model space. -/
@[expose] def inclusion : OpenPartialHomeomorph Domain V where
  toFun x := fun _ ↦ x.val
  invFun z := if h : z 0 ∈ B then ⟨z 0,h⟩ else ⟨0,Metric.mem_ball_self zero_lt_one⟩
  source := univ
  target := {z | z 0 ∈ B}
  map_source' x _ := x.property
  map_target' z _ := mem_univ _
  left_inv' x _ := dite_eq_left x.property
  right_inv' z hz := by
    have h : z 0 ∈ B := hz
    rw [dite_eq_left h]
    exact funext fun i ↦ congrArg z (Subsingleton.elim 0 i)
  open_source := isOpen_univ
  open_target := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).preimage (continuous_apply (0 : Fin 1))
  continuousOn_toFun := (continuous_pi fun _ ↦ continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (continuous_apply (0 : Fin 1)).continuousOn.congr ?_
    intro z hz
    dsimp only [Function.comp_apply]
    rw [dite_eq_left (show z 0 ∈ B from hz)]

variable [IsCancelSMul Γ Domain]

theorem quotient_local : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ Domain)) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul

/-- All local lifts to the unit disk. -/
instance instCharted : ChartedSpace V (Surface Γ) where
  atlas := {e | e.target ⊆ inclusion.target ∧
    ⇑e.symm = Quotient.mk (MulAction.orbitRel Γ Domain) ∘ inclusion.symm}
  chartAt x := ((quotient_local Γ).localInverseAt x.out).trans inclusion
  mem_chart_source x := by
    have h := (quotient_local Γ).apply_self_mem_localInverseAt_source (x := x.out)
    rw [Quotient.out_eq] at h
    exact ⟨h,mem_univ _⟩
  chart_mem_atlas x := by
    refine ⟨fun _ hy ↦ hy.1,?_⟩
    exact congrArg (fun f : Domain → Surface Γ ↦ f ∘ inclusion.symm)
      ((quotient_local Γ).localInverseAt_symm x.out)

theorem target (e : Chart 1 (Surface Γ)) (z : V) (hz : z ∈ e.val.target) :
    ‖z 0‖ < 1 := by
  have h : z 0 ∈ B := e.property.1 hz
  simpa [Metric.mem_ball] using h

theorem chart_symm (e : Chart 1 (Surface Γ)) :
    ⇑e.val.symm = Quotient.mk (MulAction.orbitRel Γ Domain) ∘ inclusion.symm :=
  e.property.2


/-- A transition near each point is a single deck transformation. -/
theorem deck_transition (e f : Chart 1 (Surface Γ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) :
    ∃ g : Γ, (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] fun w ↦ action g (w 0) := by
  let v := f.val (e.val.symm z)
  have hv : v ∈ f.val.target := f.val.map_source h
  have he : f.val.symm v = e.val.symm z := f.val.left_inv h
  rw [chart_symm,chart_symm] at he
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
  have hU : z ∈ inclusion.target := e.property.1 hz
  let F := fun w : V ↦ inclusion (g • inclusion.symm w)
  have hF : ContinuousAt F z := (inclusion.continuousAt (mem_univ _)).comp
    ((continuous_const_smul g).continuousAt.comp (inclusion.continuousAt_symm hU))
  have hFz : F z = v := by
    unfold F
    exact (congrArg inclusion hg).trans (inclusion.right_inv (f.property.1 hv))
  have hm : F z ∈ f.val.target := hFz.symm ▸ hv
  refine ⟨g,?_⟩
  filter_upwards [hF.eventually (f.val.open_target.mem_nhds hm),
    inclusion.open_target.mem_nhds hU] with w hw hu
  have he' : f.val.symm (F w) = e.val.symm w := by
    rw [chart_symm,chart_symm]
    change Quotient.mk (MulAction.orbitRel Γ Domain) (inclusion.symm (inclusion
      (g • inclusion.symm w))) = Quotient.mk (MulAction.orbitRel Γ Domain) (inclusion.symm w)
    rw [inclusion.left_inv (mem_univ _)]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
  rw [← he', f.val.right_inv hw]
  have hu' : (inclusion.symm w).val = w 0 := congrFun (inclusion.right_inv hu) 0
  exact (action_apply Γ g (inclusion.symm w)).symm.trans (congrArg (action g) hu')

theorem transition
    (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B)
    (e f : Chart 1 (Surface Γ)) (z : V) (hz : z ∈ e.val.target)
    (h : e.val.symm z ∈ f.val.source) :
    ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g B ∧ DifferentiableOn ℂ h B ∧
      MapsTo g B B ∧ MapsTo h B B ∧ LeftInvOn h g B ∧
      (fun w ↦ f.val (e.val.symm w) 0) =ᶠ[𝓝 z] fun w ↦ g (w 0) := by
  obtain ⟨g,hg⟩ := deck_transition Γ e f z hz h
  exact ⟨action g,action g⁻¹,hh g,hh g⁻¹,action_mapsTo Γ g,
    action_mapsTo Γ g⁻¹,action_leftInvOn Γ g,hg⟩

/-- The induced atlas is complex analytic for a holomorphic action. -/
theorem manifold (hh : ∀ g : Γ, DifferentiableOn ℂ (action g) B) :
    IsManifold 𝓘(ℂ, V) ω (Surface Γ) := by
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℂ ω (f ∘ e.symm) z
  obtain ⟨g,hg⟩ := deck_transition Γ ⟨e,he⟩ ⟨f,hf⟩ z hz.1.1 hz.1.2
  have hU : z 0 ∈ B := (⟨e,he⟩ : Chart 1 (Surface Γ)).property.1 hz.1.1
  have hd : ContDiffAt ℂ ω (action g) (z 0) :=
    ((hh g).contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hU)
  apply contDiffAt_pi.mpr
  intro i
  rw [Subsingleton.elim i 0]
  have hc : ContDiffAt ℂ ω (fun w : V ↦ action g (w 0)) z :=
    hd.comp (f := fun w : V ↦ w 0) (g := action g) z (contDiffAt_apply ℂ _ 0 z)
  exact hc.congr_of_eventuallyEq hg

end KAWA.Disc
