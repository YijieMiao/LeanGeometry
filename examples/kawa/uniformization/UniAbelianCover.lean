module

public import UniAbelianDisk
public import Mathlib.Geometry.Manifold.Diffeomorph
import all DiscSchwarz
import Mathlib.Tactic.Linarith

/-! # No abelian disk cover of a compact space

Fiber transitivity suffices for descending a displacement function. No
choice of fundamental domain or lower displacement estimate is needed.
-/

public section
noncomputable section
namespace KAWA.Uni
open Set Filter Metric TopologicalSpace
open scoped Topology Manifold ContDiff ComplexConjugate
local notation "D" => ball (0 : ℂ) 1
abbrev unitOpenDisk : Opens ℂ := ⟨ball (0 : ℂ) 1,isOpen_ball⟩
local notation "U" => unitOpenDisk
local notation "J" => 𝓘(ℂ)
set_option maxHeartbeats 900000

/-- A continuous real function constant along fibers of a quotient map onto a
compact space attains a maximum, even when its domain is not compact. -/
theorem fiber_max {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [CompactSpace X] [Nonempty M] {p : M → X} (hp : Topology.IsQuotientMap p)
    {u : M → ℝ} (hu : Continuous u) (hc : ∀ x y, p x = p y → u x = u y) :
    ∃ z : M, ∀ x, u x ≤ u z := by
  choose s hs using hp.surjective
  have he : (u ∘ s) ∘ p = u := funext fun x ↦ hc _ _ (hs (p x))
  have hcont : Continuous (u ∘ s) := hp.continuous_iff.mpr (he.symm ▸ hu)
  have hn : (univ : Set X).Nonempty := ⟨p (Classical.arbitrary M),trivial⟩
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn hn hcont.continuousOn
  exact ⟨s x,fun y ↦ (hc y _ (hs (p y)).symm).le.trans (hm (mem_univ (p y)))⟩

/-- Extend a self-map set-theoretically to the plane. Analytic assertions are
restricted to the disk itself. -/
@[expose] def diskExtend (f : ↥U → ↥U) : ℂ → ℂ :=
  Function.extend (Subtype.val : ↥U → ℂ) (Subtype.val ∘ f) 0

theorem diskExtend_apply (f : ↥U → ↥U) (x : ↥U) :
    diskExtend f x = (f x : ℂ) :=
  congrFun (Function.extend_comp Subtype.val_injective (Subtype.val ∘ f) (0 : ℂ → ℂ)) x

theorem diskExtend_maps (f : ↥U → ↥U) : MapsTo (diskExtend f) D D := by
  intro z hz
  rw [show diskExtend f z = _ from diskExtend_apply f ⟨z,hz⟩]
  exact (f ⟨z,hz⟩).property

theorem diskExtend_diff {f : ↥U → ↥U} (hf : ContMDiff J J ω f) :
    DifferentiableOn ℂ (diskExtend f) D := by
  have he : ContMDiff J J ω (diskExtend f ∘ (Subtype.val : ↥U → ℂ)) := by
    rw [show diskExtend f ∘ (Subtype.val : ↥U → ℂ) =
      (Subtype.val : ↥U → ℂ) ∘ f from funext (diskExtend_apply f)]
    exact contMDiff_subtype_val.comp hf
  intro z hz
  have h : ContMDiffAt J J ω (diskExtend f) z :=
    contMDiffAt_subtype_iff.mp (he ⟨z,hz⟩)
  exact ((contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)).differentiableWithinAt

theorem disk_isometry (g : Diffeomorph J J ↥U ↥U ω) (z w : ↥U) :
    separation (g z) (g w) = separation z w := by
  have hi : LeftInvOn (diskExtend g.symm) (diskExtend g) D := by
    intro x hx
    rw [show diskExtend g x = _ from diskExtend_apply g ⟨x,hx⟩,diskExtend_apply,
      g.symm_apply_apply]
  have h := separation_preserved (diskExtend_diff g.contMDiff)
    (diskExtend_diff g.symm.contMDiff) (diskExtend_maps g) (diskExtend_maps g.symm) hi
    (show (z : ℂ) ∈ D from z.property) (show (w : ℂ) ∈ D from w.property)
  rwa [diskExtend_apply,diskExtend_apply] at h

theorem disk_displacement_identity (g : Diffeomorph J J ↥U ↥U ω)
    {c : ℝ} (hc : c < 1) (h : ∀ z : ↥U, separation z (g z) ≤ c) :
    ∀ z : ↥U, g z = z := by
  have he := disk_identity (diskExtend_diff g.contMDiff) (diskExtend_maps g) hc
    (fun z hz ↦ by
      rw [show diskExtend g z = _ from diskExtend_apply g ⟨z,hz⟩]
      exact h ⟨z,hz⟩)
  intro z
  exact Subtype.ext ((diskExtend_apply g z).symm.trans (he z.property))

variable {M X Γ : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace X]
  [CompactSpace X] (p : M → X) (hp : Topology.IsQuotientMap p)
  (deck : Γ → Diffeomorph J J M M ω)
  (ht : ∀ x y, p x = p y → ∃ γ, deck γ x = y)
  (hc : ∀ γ δ x, deck γ (deck δ x) = deck δ (deck γ x))
  (e : Diffeomorph J J M ↥U ω)

include hp ht hc e in
theorem disk_deck_identity (γ : Γ) (x : M) : deck γ x = x := by
  let g (δ : Γ) := (e.symm.trans (deck δ)).trans e
  let u : M → ℝ := fun y ↦ separation (e y) (e (deck γ y))
  have hu : Continuous u := by
    have h₁ : Continuous fun y ↦ (e y : ℂ) := continuous_subtype_val.comp e.continuous
    have h₂ := h₁.comp (deck γ).continuous
    exact (h₂.sub h₁).norm.div (continuous_const.sub (h₁.star.mul h₂)).norm
      (fun y ↦ norm_ne_zero_iff.mpr (disk_ne (e y).property (e (deck γ y)).property))
  have hv (y z : M) (h : p y = p z) : u y = u z := by
    obtain ⟨δ,rfl⟩ := ht y z h
    have h' := disk_isometry (g δ) (e y) (e (deck γ y))
    change separation (e (deck δ (e.symm (e y)))) (e (deck δ (e.symm (e (deck γ y))))) =
      separation (e y) (e (deck γ y)) at h'
    rw [e.symm_apply_apply,e.symm_apply_apply,hc δ γ] at h'
    exact h'.symm
  let : Nonempty M := ⟨x⟩
  obtain ⟨z,hz⟩ := fiber_max hp hu hv
  have hlt : u z < 1 := separation_lt_one (e z).property (e (deck γ z)).property
  have hle (w : ↥U) : separation w (g γ w) ≤ u z := by
    have h := hz (e.symm w)
    unfold u at h
    rw [e.apply_symm_apply] at h
    exact h
  have h := disk_displacement_identity (g γ) hlt hle (e x)
  change e (deck γ (e.symm (e x))) = e x at h
  rw [e.symm_apply_apply] at h
  exact e.injective h

include hp ht hc e in
theorem no_abelian_disk_cover : False := by
  have hi : Function.Injective p := by
    intro x y h
    obtain ⟨γ,rfl⟩ := ht x y h
    exact (disk_deck_identity p hp deck ht hc e γ x).symm
  let : Nonempty M := ⟨e.symm ⟨0,mem_ball_self zero_lt_one⟩⟩
  have hu : Continuous fun y ↦ ‖(e y : ℂ)‖ :=
    (continuous_subtype_val.comp e.continuous).norm
  obtain ⟨z,hz⟩ := fiber_max hp hu (fun _ _ h ↦ congrArg (fun y ↦ ‖(e y : ℂ)‖) (hi h))
  have h₁ : ‖(e z : ℂ)‖ < 1 := mem_ball_zero_iff.mp (e z).property
  obtain ⟨r,h₀,hr⟩ := exists_between h₁
  have he : ‖(r : ℂ)‖ = r :=
    (Complex.norm_real r).trans (Real.norm_of_nonneg ((norm_nonneg _).trans h₀.le))
  let w : ↥U := ⟨r,mem_ball_zero_iff.mpr (he.trans_lt hr)⟩
  have h := hz (e.symm w)
  rw [e.apply_symm_apply] at h
  exact h₀.not_ge (he.ge.trans h)

end KAWA.Uni
