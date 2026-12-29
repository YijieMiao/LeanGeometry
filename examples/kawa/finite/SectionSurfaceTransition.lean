module

public import RuledBlowdown
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Changes of coordinates along the exceptional section of the blowup

Use an arbitrary chart from the maximal holomorphic atlas for a local
description of a curve. The differential into the affine coordinates of
Example 3.16 is injective and preserves tangency to the exceptional divisor.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
local notation "J" => 𝓘(ℂ, V)
variable {e : OpenPartialHomeomorph Surface V} {z : V}
set_option maxHeartbeats 1150000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

/-- The differential is injective and varies continuously throughout
the genuine overlap of the maximal chart and an affine chart. -/
theorem surface_transition (he : e ∈ maximalAtlas J ω Surface) (f : Chart 2 Surface)
    (hz : z ∈ e.target) (hx : e.symm z ∈ f.val.source) :
    Function.Injective (fderiv ℂ (f.val ∘ e.symm) z) ∧
    ContinuousAt (fderiv ℂ (f.val ∘ e.symm)) z ∧ ContDiffAt ℂ ω (f.val ∘ e.symm) z := by
  have hf := subset_maximalAtlas (I := J) (n := ω) f.property
  have hs : ContDiffAt ℂ ω (f.val ∘ e.symm) z :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hf hx).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he hz))
  refine ⟨?_,(hs.fderiv_right (m := 0) (by simp)).continuousAt,hs⟩
  have hm : f.val.symm (f.val (e.symm z)) ∈ e.source := by
    rw [f.val.left_inv hx]
    exact e.map_target hz
  have ht : ContDiffAt ℂ ω (e ∘ f.val.symm) (f.val (e.symm z)) :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he hm).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas hf (f.val.map_source hx)))
  have h : (e ∘ f.val.symm) ∘ (f.val ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.eventually_mem hz,
      (e.continuousAt_symm hz).tendsto.eventually
        (f.val.open_source.eventually_mem hx)] with y hy hy'
    simp only [Function.comp_apply,f.val.left_inv hy',e.right_inv hy,id_eq]
  have hd := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z (ht.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
    fderiv_id] at hd
  exact Function.LeftInverse.injective
    (g := fderiv ℂ (e ∘ f.val.symm) (f.val (e.symm z))) (fun v ↦ DFunLike.congr_fun hd v)

/-- A local parametrization of the exceptional curve by the first
coordinate differentiates into the first coordinate of either finite chart. -/
theorem surface_transition_exceptional (he : e ∈ maximalAtlas J ω Surface) (i : Bool)
    (hz : z ∈ e.target) (hx : e.symm z ∈ (chart i false).val.source) (hz₁ : z 1 = 0)
    (h : ∀ᶠ y in 𝓝 z, y 1 = 0 → e.symm y ∈ range exceptional) :
    (fderiv ℂ ((chart i false).val ∘ e.symm) z ![1,0]) 1 = 0 := by
  let f := chart i false
  let H := f.val ∘ e.symm
  let v : V := ![1,0]
  let p : ℂ → V := fun t ↦ z + t • v
  let π : V →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have hp : HasDerivAt p v 0 := by
    simpa only [p,one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z)
  have hp₀ : p 0 = z := by simp [p]
  have ht : Tendsto p (𝓝 0) (𝓝 z) := hp₀ ▸ hp.continuousAt.tendsto
  have h0 : π ∘ (H ∘ p) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    filter_upwards [ht.eventually h,ht.eventually
      ((e.continuousAt_symm hz).tendsto.eventually
        (f.val.open_source.eventually_mem hx))] with t ht' hy
    have hv : p t 1 = 0 := by
      change z 1 + t * v 1 = 0
      rw [hz₁,show v 1 = 0 from rfl,mul_zero,add_zero]
    have hh := ht' hv
    rw [range_exceptional] at hh
    apply (exceptional_iff i (H (p t))).mp
    change blowdown (f.val.symm (f.val (e.symm (p t)))) = center
    rw [f.val.left_inv hy]
    exact hh
  have hd : DifferentiableAt ℂ H z :=
    (surface_transition he f hz hx).2.2.differentiableAt (by simp)
  have hder := π.hasFDerivAt.comp_hasDerivAt 0 (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp₀.symm)
  exact hder.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h0)

end KAWA.Ruled
