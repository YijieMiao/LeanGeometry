module

public import TorusAtlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! # Holomorphic maps between compact complex tori lift to affine maps -/

public section
noncomputable section
namespace KAWA.Torus
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 1 → ℂ)
local notation "J" => 𝓘(ℂ,V)
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable (Λ Γ : AddSubgroup ℂ) [DiscreteTopology Λ] [DiscreteTopology Γ]

private def embedLine (x : ℂ) : V := fun _ ↦ x

private theorem embed_diff (x : ℂ) : DifferentiableAt ℂ embedLine x := by
  unfold embedLine
  fun_prop

private theorem quotient_mdifferentiable (x : ℂ) :
    MDifferentiableAt 𝓘(ℂ,ℂ) J (QuotientAddGroup.mk : ℂ → ℂ ⧸ Λ) x := by
  let e := (projection_local Λ).localInverseAt (embedLine x)
  have he : e ∈ atlas V (ℂ ⧸ Λ) := (projection_local Λ).localInverseAt_symm _
  have hx : embedLine x ∈ e.target := (projection_local Λ).self_mem_localInverseAt_target
  have ht := mdifferentiableAt_atlas_symm (I := J) he hx
  rw [show ⇑e.symm = projection Λ from (projection_local Λ).localInverseAt_symm _] at ht
  exact ht.comp x (mdifferentiableAt_iff_differentiableAt.mpr (embed_diff x))

private theorem lift_diff (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ) (hf : MDifferentiable J J f)
    (F : C(ℂ,ℂ)) (hF : ∀ x, (QuotientAddGroup.mk (F x) : ℂ ⧸ Γ) =
      f (QuotientAddGroup.mk x)) : Differentiable ℂ F := by
  intro x
  let e := (projection_local Γ).localInverseAt (embedLine (F x))
  have he : e ∈ atlas V (ℂ ⧸ Γ) := (projection_local Γ).localInverseAt_symm _
  have hx : embedLine (F x) ∈ e.target := (projection_local Γ).self_mem_localInverseAt_target
  have hx' : (f ∘ QuotientAddGroup.mk) x ∈ e.source := by
    rw [Function.comp_apply,← hF]
    exact (projection_local Γ).apply_self_mem_localInverseAt_source (x := embedLine (F x))
  have hd := (mdifferentiableAt_atlas (I := J) he hx').comp x
    ((hf _).comp x (quotient_mdifferentiable Λ x))
  let P : V → ℂ := fun z ↦ z 0
  have hP : Differentiable ℂ P := by unfold P; fun_prop
  apply ((hP _).comp x hd.differentiableAt).congr_of_eventuallyEq
  have hcont := (embed_diff (F x)).continuousAt.comp F.continuous.continuousAt
  filter_upwards [hcont.eventually (e.open_target.mem_nhds hx)] with y hy
  have eq : e.symm (embedLine (F y)) = f (QuotientAddGroup.mk y) := by
    rw [show ⇑e.symm = projection Γ from (projection_local Γ).localInverseAt_symm _]
    exact hF y
  change F y = P (e (f (QuotientAddGroup.mk y)))
  change embedLine (F y) ∈ e.target at hy
  rw [← eq,e.right_inv hy]
  rfl

/-- A holomorphic map between these quotient curves lifts to an entire function. -/
theorem entire_lift (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ) (hf : MDifferentiable J J f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, (QuotientAddGroup.mk (F z) : ℂ ⧸ Γ) = f (QuotientAddGroup.mk z) := by
  let g : C(ℂ,ℂ ⧸ Γ) := ⟨f ∘ QuotientAddGroup.mk,
    hf.continuous.comp QuotientAddGroup.continuous_mk⟩
  have hd : IsDiscrete (Γ : Set ℂ) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hp := (Γ.isAddQuotientCoveringMap_of_comm hd).isCoveringMap
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨F,⟨_,hF⟩,_⟩ := hp.existsUnique_continuousMap_lifts g 0 a ha
  exact ⟨F,lift_diff Λ Γ f hf F (congrFun hF),congrFun hF⟩


omit [DiscreteTopology Λ] in
private theorem period_deriv (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ) {F : ℂ → ℂ}
    (hd : Differentiable ℂ F)
    (he : ∀ z, (QuotientAddGroup.mk (F z) : ℂ ⧸ Γ) = f (QuotientAddGroup.mk z))
    (a : ℂ) (ha : a ∈ Λ) (z : ℂ) : deriv F (z + a) = deriv F z := by
  let g : ℂ → ℂ := fun x ↦ F (x + a) - F x
  have hg : Continuous g := (hd.continuous.comp (continuous_id.add continuous_const)).sub hd.continuous
  have hm : MapsTo g univ (Γ : Set ℂ) := by
    intro x _
    apply (QuotientAddGroup.eq_iff_sub_mem (N := Γ) (x := F (x+a)) (y := F x)).mp
    rw [he,he,QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff a (N := Λ)).mpr ha,add_zero]
  have hΓ : IsDiscrete (Γ : Set ℂ) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hfun : (fun x ↦ F (x + a)) = fun x ↦ F x + g 0 := by
    funext x
    exact sub_eq_iff_eq_add'.mp
      (isPreconnected_univ.constant_of_mapsTo hΓ hg.continuousOn hm
        (mem_univ x) (mem_univ 0))
  rw [← deriv_comp_add_const F a z,hfun,deriv_add_const]

omit [DiscreteTopology Λ] in
private theorem deriv_bounded [CompactSpace (ℂ ⧸ Λ)] (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ) {F : ℂ → ℂ}
    (hd : Differentiable ℂ F)
    (he : ∀ z, (QuotientAddGroup.mk (F z) : ℂ ⧸ Γ) = f (QuotientAddGroup.mk z)) :
    Bornology.IsBounded (range (deriv F)) := by
  let p : C(ℂ,ℂ ⧸ Λ) := ⟨QuotientAddGroup.mk,QuotientAddGroup.continuous_mk⟩
  have hp : Topology.IsQuotientMap p := QuotientAddGroup.isQuotientMap_mk Λ
  let d : C(ℂ,ℂ) := ⟨deriv F, hd.deriv.continuous⟩
  have hl : Function.FactorsThrough d p := by
    intro x y hxy
    have hz : x - y ∈ Λ := (QuotientAddGroup.eq_iff_sub_mem (N := Λ)).mp hxy
    simpa [d] using period_deriv Λ Γ f hd he (x-y) hz y
  let b := hp.lift d hl
  apply (isCompact_range b.continuous).isBounded.subset
  rintro _ ⟨x,rfl⟩
  exact ⟨p x,DFunLike.congr_fun (hp.lift_comp d hl) x⟩

/-- The lift of a holomorphic map out of a compact complex torus is affine. -/
theorem affine_lift [CompactSpace (ℂ ⧸ Λ)] (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ)
    (hf : MDifferentiable J J f) :
    ∃ a b : ℂ, ∀ z : ℂ, f (QuotientAddGroup.mk z) = QuotientAddGroup.mk (a * z + b) := by
  obtain ⟨F,hd,he⟩ := entire_lift Λ Γ f hf
  let a := deriv F 0
  have hd' (x : ℂ) : deriv F x = a :=
    hd.deriv.apply_eq_apply_of_bounded (deriv_bounded Λ Γ f hd he) x 0
  have hdiff : Differentiable ℂ (fun x ↦ F x - a * x) := hd.sub (by fun_prop)
  have hzero (x : ℂ) : deriv (fun x ↦ F x - a * x) x = 0 := by
    have h := ((hd x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul a)).deriv
    exact h.trans (by rw [hd',mul_one,sub_self])
  refine ⟨a,F 0,fun z ↦ ?_⟩
  have h := is_const_of_deriv_eq_zero hdiff hzero z 0
  simp only [mul_zero,sub_zero] at h
  rw [← he,sub_eq_iff_eq_add'.mp h]


/-- Injectivity forces the domain lattice to be the full inverse image of
the target lattice under complex multiplication by the slope. -/
theorem injective_lattice [CompactSpace (ℂ ⧸ Λ)] (f : (ℂ ⧸ Λ) → ℂ ⧸ Γ)
    (hf : MDifferentiable J J f) (hinj : Function.Injective f) :
    ∃ a : ℂ, ∀ z : ℂ, z ∈ Λ ↔ a * z ∈ Γ := by
  obtain ⟨a,b,h⟩ := affine_lift Λ Γ f hf
  refine ⟨a,fun z ↦ ?_⟩
  have he := hinj.eq_iff (a := QuotientAddGroup.mk z) (b := QuotientAddGroup.mk (0 : ℂ))
  rw [h,h,mul_zero,zero_add,QuotientAddGroup.eq_iff_sub_mem,add_sub_cancel_right,
    QuotientAddGroup.eq_iff_sub_mem,sub_zero] at he
  exact he.symm

end KAWA.Torus
