module

public import LeanGeometry.Analysis.PDE.HolderDescent
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import all LeanGeometry.Analysis.PDE.HolderDescent
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Smooth descent of Hölder graph maps on overlapping charts

The pullback to disjoint chart pieces is a linear isometry. Differentiating
a map with values in its image keeps the derivative in that image, since
difference quotients lie in the closed range. This argument also applies
to the induced isometry on each successive space of linear maps.
-/

public section
namespace LeanGeometry.holderGraph
open Filter
open scoped Topology ContDiff

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Reflection

variable {Y : Type v} {Z : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y]
  {f : E → Y} {x : E}

private theorem differentiable_of_isometric_comp (A : Y →ₗᵢ[ℝ] Z) {D : E →L[ℝ] Z}
    (hd : HasFDerivAt (A ∘ f) D x) : DifferentiableAt ℝ f x := by
  have hr (v : E) : D v ∈ A.range := by
    refine A.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      (hd.hasLineDerivAt v).tendsto_slope_zero (Eventually.of_forall fun t ↦ ?_)
    refine ⟨t⁻¹ • (f (x + t • v) - f x), ?_⟩
    simp only [Function.comp_apply, map_smul, map_sub]
  let B := D.codRestrict A.range hr
  let L := A.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B
  have he (v : E) : A (L v) = D v :=
    congrArg Subtype.val (A.equivRange.apply_symm_apply (B v))
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  intro ε hε
  filter_upwards [hd hε] with y hy
  rw [← A.norm_map, map_sub, map_sub, he]
  exact hy

omit [CompleteSpace Y] in
private theorem zero_of_isometric_comp (A : Y →ₗᵢ[ℝ] Z)
    (h : ContDiffAt ℝ 0 (A ∘ f) x) : ContDiffAt ℝ 0 f x := by
  obtain ⟨s,hs,hc⟩ := contDiffAt_zero.mp h
  exact contDiffAt_zero.mpr ⟨s,hs,A.isometry.isEmbedding.isInducing.continuousOn_iff.mpr hc⟩

private theorem succ_of_isometric_comp (A : Y →ₗᵢ[ℝ] Z) (k : ℕ)
    (ih : ∀ g : E → E →L[ℝ] Y,
      ContDiffAt ℝ k ((A.postcomp : (E →L[ℝ] Y) →ₗᵢ[ℝ] (E →L[ℝ] Z)) ∘ g) x →
      ContDiffAt ℝ k g x)
    (h : ContDiffAt ℝ (k + 1) (A ∘ f) x) : ContDiffAt ℝ (k + 1) f x := by
  obtain ⟨D,⟨s,hs,hd⟩,hc⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h
  have hf (y : E) (hy : y ∈ s) : DifferentiableAt ℝ f y :=
    differentiable_of_isometric_comp A (hd y hy)
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fderiv ℝ f,⟨s,hs,fun y hy ↦ (hf y hy).hasFDerivAt⟩,ih _ (hc.congr_of_eventuallyEq ?_)⟩
  filter_upwards [hs] with y hy
  exact (A.toContinuousLinearMap.hasFDerivAt.comp y (hf y hy).hasFDerivAt).unique (hd y hy)

end Reflection

private theorem finite_of_isometric_comp {Y : Type (max u v)} {Z : Type (max u w)}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Y] (A : Y →ₗᵢ[ℝ] Z) (k : ℕ) {f : E → Y} {x : E}
    (h : ContDiffAt ℝ k (A ∘ f) x) : ContDiffAt ℝ k f x := by
  induction k generalizing Y Z with
  | zero => exact zero_of_isometric_comp A h
  | succ k ih =>
    exact succ_of_isometric_comp A k (fun _ hg ↦ ih _ hg) h

private theorem smooth_of_isometric_comp {Y : Type v} {Z : Type w}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Y] (A : Y →ₗᵢ[ℝ] Z) {f : E → Y} {x : E}
    (h : ContDiffAt ℝ ∞ (A ∘ f) x) : ContDiffAt ℝ ∞ f x := by
  rw [contDiffAt_infty] at h ⊢
  rintro (_ | k)
  · exact zero_of_isometric_comp A (h 0)
  · exact succ_of_isometric_comp A k
      (fun _ hg ↦ finite_of_isometric_comp _ k hg) (h (k+1))

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ} {π : P → X}
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)

private theorem pullback_isometry (hπ : Function.Surjective π) :
    ∃ A : ↥H →ₗᵢ[ℝ] ↥G, ∀ (u : H) (p : P), (A u).val.1 p = u.val.1 (π p) := by
  have h (u : H) : ∃ v : G, ∀ p, v.val.1 p = u.val.1 (π p) := by
    have hb := (norm_le_iff u (norm_nonneg _)).mp le_rfl
    exact exists_of_bound (a := a) (b := b) (d := d) (fun p ↦ u.val.1 (π p))
      (fun p ↦ hb.1 (π p)) (fun q ↦ hb.2 q)
  choose A hA using h
  let T : ↥H →ₗ[ℝ] ↥G :=
    { toFun := A
      map_add' := by
        intro u v
        apply ext
        intro p
        change (A (u+v)).val.1 p = (A u).val.1 p + (A v).val.1 p
        rw [hA,hA,hA]
        rfl
      map_smul' := by
        intro c u
        apply ext
        intro p
        change (A (c • u)).val.1 p = c * (A u).val.1 p
        rw [hA,hA]
        rfl }
  have hn (u : H) : ‖A u‖ = ‖u‖ := by
    refine le_antisymm ?_ (norm_down hπ _ _ (fun p ↦ (hA u p).symm))
    have hb := (norm_le_iff u (norm_nonneg _)).mp le_rfl
    apply (norm_le_iff (A u) (norm_nonneg _)).mpr
    simp only [hA]
    exact ⟨fun p ↦ hb.1 (π p), fun q ↦ hb.2 q⟩
  exact ⟨⟨T,hn⟩,hA⟩

/-- A smooth family of local Hölder data agreeing on every fiber near the
base point descends to a smooth family on the common space. No smoothness
of a section of the projection is required. -/
theorem exists_smooth_descent (hπ : Function.Surjective π)
    {F : E → G} {x : E} (hF : ContDiffAt ℝ ∞ F x)
    (hov : ∀ᶠ y in 𝓝 x, ∀ p q, π p = π q → (F y).val.1 p = (F y).val.1 q) :
    ∃ g : E → H, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, ∀ p, (g y).val.1 (π p) = (F y).val.1 p := by
  obtain ⟨A,hA⟩ := pullback_isometry (a := a) (b := b) (d := d) hπ
  have hd := hF.hasStrictFDerivAt (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  obtain ⟨g,_,_,_,hg⟩ := exists_strict_descent hπ hd hov
  refine ⟨g, smooth_of_isometric_comp A (hF.congr_of_eventuallyEq ?_), hg⟩
  filter_upwards [hg] with y hy
  exact ext fun p ↦ (hA (g y) p).trans (hy p)

end LeanGeometry.holderGraph
