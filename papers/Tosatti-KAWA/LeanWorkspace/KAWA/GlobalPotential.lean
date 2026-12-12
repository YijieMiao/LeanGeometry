module

public import LeanWorkspace.KAWA.ClosedForms
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Global potentials for KAWA §2.1

The complex atlas gives a real smooth atlas by scalar restriction. In each
chart we use the real exterior derivative of the one-form
`dᶜφ(v) = -dφ(iv)/2`. The holomorphic chain rule proves compatibility on
overlaps. The resulting linear map into closed real (1,1) forms supplies
the denominator of the quotient defining H¹˒¹.
-/

public section

namespace KAWA

open Set Filter IsManifold Matrix
open scoped Topology Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X]

/-- The same atlas is real smooth by restriction of scalars. -/
theorem real_smooth_manifold : IsManifold 𝓘(ℝ, V(n)) ∞ X where
  compatible := by
    intro e f he hf
    obtain ⟨h, h'⟩ := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, V(n))) he hf
    constructor
    · exact (h.of_le (m := ∞) (by simp)).restrict_scalars ℝ
    · exact (h'.of_le (m := ∞) (by simp)).restrict_scalars ℝ

/-- Holomorphic coordinate change at a point of an overlap. -/
theorem chart_change_contDiffAt (e f : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    ContDiffAt ℂ ω (f.val ∘ e.val.symm) z := by
  have he := subset_maximalAtlas (I := 𝓘(ℂ, V(n))) (n := ω) e.property
  have hf := subset_maximalAtlas (I := 𝓘(ℂ, V(n))) (n := ω) f.property
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hf hx).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz))

/-- Smooth real potentials are smooth in every chart on its open target. -/
theorem smooth_in_chart (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (φ ∘ e.val.symm) z := by
  let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
  have he := subset_maximalAtlas (I := 𝓘(ℝ, V(n))) (n := ∞) e.property
  exact contMDiffAt_iff_contDiffAt.mp ((φ.contMDiff _).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz))

/-- Smoothness of the local two-form obtained from a smooth potential. -/
theorem contDiffAt_extDeriv_dC {g : V(n) → ℝ} {z : V(n)} (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y))) z := by
  have hd := (dC (Fin n)).contDiff.contDiffAt.comp z (hg.fderiv_right (m := ∞) (by simp))
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V(n) ℝ
    (n := 1)).contDiff.contDiffAt.comp z (hd.fderiv_right (m := ∞) (by simp))

/-- Additivity uses only a neighbourhood of the point. -/
theorem extDeriv_dC_add {g h : V(n) → ℝ} {z : V(n)} (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) :
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (g + h) y)) z =
      extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y)) z +
      extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ h y)) z := by
  have he : (fun y ↦ dC (Fin n) (fderiv ℝ (g + h) y)) =ᶠ[𝓝 z]
      (fun y ↦ dC (Fin n) (fderiv ℝ g y)) + (fun y ↦ dC (Fin n) (fderiv ℝ h y)) := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y hy hy'
    rw [fderiv_add (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero), map_add]
    rfl
  rw [he.extDeriv_eq]
  exact extDeriv_add ((dC (Fin n)).differentiableAt.comp z
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
    ((dC (Fin n)).differentiableAt.comp z
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)

/-- Homogeneity of the local operator. -/
theorem extDeriv_dC_smul (c : ℝ) (g : V(n) → ℝ) (z : V(n)) :
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (c • g) y)) z =
      c • extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ g y)) z := by
  simp only [fderiv_const_smul_field, Pi.smul_apply, map_smul]
  exact extDeriv_smul c (fun y ↦ dC (Fin n) (fderiv ℝ g y))

/-- Store the chartwise exterior derivative on each target, extending by
zero away from that target. -/
@[expose] noncomputable def rawDDC (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    RawForm n X := by
  classical
  exact fun e z ↦ if z ∈ e.val.target then
    extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) y)) z else 0

omit [IsManifold 𝓘(ℂ, V(n)) ω X] in
theorem rawDDC_apply (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    rawDDC φ e z = extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) y)) z := by
  simp only [rawDDC, ite_eq_left hz]

/-- The exterior derivative of the local one-form is closed, real of type
(1,1), and compatible with all holomorphic changes of chart. -/
theorem rawDDC_mem (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) :
    rawDDC φ ∈ closedForms n X := by
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [rawDDC, ite_eq_right hz]
  · intro e z hz
    have h := smooth_in_chart φ e hz
    have h₂ := h.of_le (m := 2) (by simp)
    have he : rawDDC φ e =ᶠ[𝓝 z]
        extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) y)) :=
      (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ rawDDC_apply φ e hy
    refine ⟨(contDiffAt_extDeriv_dC h).congr_of_eventuallyEq he, ?_,
      leviMatrix (fderiv ℝ (fderiv ℝ (φ ∘ e.val.symm)) z), isHermitian_leviMatrix h₂, ?_⟩
    · rw [he.extDeriv_eq]
      exact extDeriv_extDeriv_dC_at (h.of_le (by simp))
    · intro u v
      rw [rawDDC_apply φ e hz, extDeriv_dC_eq h₂, dotProduct_leviMatrix]
  · intro e f z hz hx u v
    have hf := f.val.map_source hx
    have he : φ ∘ e.val.symm =ᶠ[𝓝 z] (φ ∘ f.val.symm) ∘ (f.val ∘ e.val.symm) := by
      filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
        (f.val.open_source.eventually_mem hx)] with y hy
      simp only [Function.comp_apply, f.val.left_inv hy]
    rw [rawDDC_apply φ e hz, rawDDC_apply φ f hf,
      ← Function.comp_def (dC (Fin n)), ((he.fderiv (𝕜 := ℝ)).fun_comp (dC (Fin n))).extDeriv_eq]
    exact extDeriv_dC_comp_complex ((smooth_in_chart φ f hf).of_le (by simp))
      ((chart_change_contDiffAt e f hz hx).of_le (by simp)) u v

variable (n X) in
/-- The real linear operator `i ∂∂̄` on smooth real-valued functions on X. -/
@[expose] noncomputable def ddC :
    C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] ↥(closedForms n X) where
  toFun φ := ⟨rawDDC φ, rawDDC_mem φ⟩
  map_add' φ ψ := by
    apply Subtype.ext
    change rawDDC (φ + ψ) = rawDDC φ + rawDDC ψ
    funext e z
    by_cases hz : z ∈ e.val.target
    · rw [Pi.add_apply, Pi.add_apply, rawDDC_apply _ e hz, rawDDC_apply _ e hz, rawDDC_apply _ e hz]
      exact extDeriv_dC_add ((smooth_in_chart φ e hz).of_le (by simp))
        ((smooth_in_chart ψ e hz).of_le (by simp))
    · simp only [rawDDC, Pi.add_apply, ite_eq_right hz, add_zero]
  map_smul' c φ := by
    apply Subtype.ext
    change rawDDC (c • φ) = c • rawDDC φ
    funext e z
    by_cases hz : z ∈ e.val.target
    · rw [Pi.smul_apply, Pi.smul_apply, rawDDC_apply _ e hz, rawDDC_apply _ e hz]
      exact extDeriv_dC_smul c (φ ∘ e.val.symm) z
    · simp only [rawDDC, Pi.smul_apply, ite_eq_right hz, smul_zero]

/-- Evaluation in any chart, with no global extension of the chart required. -/
theorem ddC_apply (φ : C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (ddC n X φ).val e z =
      extDeriv (fun y ↦ dC (Fin n) (fderiv ℝ (φ ∘ e.val.symm) y)) z :=
  rawDDC_apply φ e hz

end KAWA
