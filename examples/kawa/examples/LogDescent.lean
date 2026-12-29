module

public import LeanGeometry.Geometry.Kahler.FirstChern
public import LeanGeometry.Geometry.Kahler.MetricTrace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # Forms from affine logarithmic weights on complex surfaces -/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter
open scoped ContDiff Manifold Topology
local notation "V" => (Fin 2 → ℂ)
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024


theorem log_descent {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℂ, V) ω X] (hu : ∀ e : Chart 2 X, e.val.target = univ)
    (d : Chart 2 X → V → ℝ) (hp : ∀ e z, 0 < d e z)
    (hs : ∀ e z, ContDiffAt ℝ ∞ (d e) z)
    (hm : ∀ (e f : Chart 2 X) z, e.val.symm z ∈ f.val.source →
      ∃ g : V → ℂ, ContDiffAt ℂ ω g z ∧ g z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, d e y = Complex.normSq (g y) * d f (f.val (e.val.symm y))) :
    (fun e ↦ localDDC (Real.log ∘ d e)) ∈ closedForms 2 X := by
  have ht (e : Chart 2 X) (z : V) : ContDiffAt ℝ ∞ (Real.log ∘ d e) z :=
    (hs e z).log (hp e z).ne'
  refine ⟨fun e z hz ↦ (hz ((hu e).symm ▸ mem_univ z)).elim,?_,?_⟩
  · intro e z _
    have h := ht e z
    have h₂ := h.of_le (m := 2) (by simp)
    refine ⟨contDiffAt_extDeriv_dC h,extDeriv_extDeriv_dC_at (h.of_le (by simp)),
      leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ d e)) z),isHermitian_leviMatrix h₂,?_⟩
    intro u v
    dsimp only
    rw [localDDC,extDeriv_dC_eq h₂,dotProduct_leviMatrix]
  intro e f z hz hx u v
  obtain ⟨g,hg,hn,hm⟩ := hm e f z hx
  have he : Real.log ∘ d e =ᶠ[𝓝 z] (fun y ↦ Real.log (Complex.normSq (g y))) +
      ((Real.log ∘ d f) ∘ (f.val ∘ e.val.symm)) := by
    filter_upwards [hm,hg.continuousAt.eventually_ne hn] with y hy h'
    simp only [Function.comp_apply,Pi.add_apply,hy,Real.log_mul
      (Complex.normSq_pos.mpr h').ne' (hp f _).ne']
  have hf := ht f (f.val (e.val.symm z))
  have hc := chart_change_contDiffAt e f hz hx
  have hh := (hc.of_le (m := ∞) (by simp)).restrict_scalars ℝ
  dsimp only
  rw [localDDC_congr he]
  unfold localDDC
  rw [extDeriv_dC_add
    ((contDiffAt_log_normSq hg hn).of_le (by simp)) ((hf.comp z hh).of_le (by simp)),
    extDeriv_dC_log_normSq_zero hg hn,zero_add]
  exact extDeriv_dC_comp_complex (hf.of_le (by simp)) (hc.of_le (by simp)) u v

end KAWA.Ruled
