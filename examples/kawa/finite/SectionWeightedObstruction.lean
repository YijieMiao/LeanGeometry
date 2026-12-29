module

public import SectionExceptionalMass
public import SectionPoleBarrier
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Module

/-! # A global obstruction to the weighted Hessian bound on KAWA p. 34

On the complement of the exceptional section the logarithmic potential
has a Levi form which extends smoothly. For ν ≥ 2 the resulting smooth
weighted form has nonpositive fiber period independently of ρ. Thus it
cannot dominate a positive multiple of the initial metric on that dense open set.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder MatrixOrder Matrix.Norms.Elementwise
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {p q : ↥(closedForms 2 Surface)} {s ν : ℝ}
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

private theorem kahler_of_lower_off_exceptional (hp : IsKahler p) {d : ℝ} (hd : 0 < d)
    (h : ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ range exceptional →
      d • metricMatrix p e z ≤ metricMatrix q e z) : IsKahler q := by
  apply (isKahler_iff_posDef _).mpr
  intro e z hz
  have hm : e.val.symm z ∈ e.val.source := e.val.map_target hz
  have ht : Tendsto e.val (𝓝 (e.val.symm z)) (𝓝 z) := by
    simpa only [e.val.right_inv hz] using (e.val.continuousAt hm).tendsto
  have hdense : ∃ᶠ x in 𝓝 (e.val.symm z), x ∈ (range exceptional)ᶜ := by
    rw [← mem_closure_iff_frequently,closure_compl,exceptional_interior_empty,compl_empty]
    exact mem_univ _
  have hle : metricMatrix (d • p) e z ≤ metricMatrix q e z := by
    apply sub_nonneg.mp
    apply Matrix.nonneg_iff_posSemidef.mpr
    refine IsClosed.mem_of_frequently_of_tendsto isClosed_setOfPred_posSemidef ?_
      (((metricMatrix_smooth q e hz).continuousAt.tendsto.comp ht).sub
        ((metricMatrix_smooth (d • p) e hz).continuousAt.tendsto.comp ht))
    refine (hdense.and_eventually (e.val.open_source.eventually_mem hm)).mono ?_
    rintro x ⟨hx,hx'⟩
    change (metricMatrix q e (e.val x) - metricMatrix (d • p) e (e.val x)).PosSemidef
    apply Matrix.nonneg_iff_posSemidef.mp
    apply sub_nonneg.mpr
    rw [metricMatrix_smul]
    exact h e _ (e.val.map_source hx') (by rwa [e.val.left_inv hx'])
  refine ⟨_,?_,metricMatrix_eval q e hz⟩
  have H := (metricMatrix_posDef (hp.smul hd) e hz).add_posSemidef
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle))
  rwa [add_sub_cancel] at H

/-- The weighted Hessian computation holds on the complement, with the
actual derivatives of the logarithmic pole and any smooth potential. -/
theorem weighted_pole_levi (hs : 0 < s) (ν : ℝ) (ρ : FunR) (e : Chart 2 Surface) (z : V)
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∉ range exceptional) :
    let f := fun x ↦ ν * Real.log (poleWeight s x) + (1 - ν) * ρ x
    leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) =
      metricMatrix (ν • (s • (baseForm - ambientForm)) + (1 - ν) • ddC 2 Surface ρ) e z := by
  intro f
  let ψ := (Real.log ∘ poleWeight s) ∘ e.val.symm
  let φ := ρ ∘ e.val.symm
  have hpos := (poleWeight_pos_iff hs _).mpr hx
  have hψ : ContDiffAt ℝ 2 ψ z := by
    let : IsManifold 𝓘(ℝ,V) ∞ Surface := real_smooth_manifold
    have he := subset_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) e.property
    exact (contMDiffAt_iff_contDiffAt.mp ((poleWeight_regular hs _ hpos).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he hz))).of_le (by simp)
  have hφ : ContDiffAt ℝ 2 φ z := (smooth_in_chart ρ e hz).of_le (by simp)
  have hf : f ∘ e.val.symm = ν • ψ + (1 - ν) • φ := rfl
  have hs₁ : ContDiffAt ℝ 2 (ν • ψ) z := hψ.const_smul ν
  have hs₂ : ContDiffAt ℝ 2 ((1 - ν) • φ) z := hφ.const_smul (1 - ν)
  have hs₃ : ContDiffAt ℝ 2 (ν • ψ + (1 - ν) • φ) z := hs₁.add hs₂
  have ha (u v : V) : (s • (baseForm - ambientForm)).val e z ![u,v] =
      localDDC ψ z ![u,v] := by
    rw [metricMatrix_eval _ _ hz,← poleWeight_levi hs e z hpos,localDDC,extDeriv_dC_eq hψ,
      dotProduct_leviMatrix]
  rw [hf]
  symm
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [dotProduct_leviMatrix,← extDeriv_dC_eq hs₃,extDeriv_dC_add hs₁ hs₂,
    extDeriv_dC_smul,extDeriv_dC_smul]
  change ν • (s • (baseForm - ambientForm)).val e z ![u,v] +
    (1 - ν) • (ddC 2 Surface ρ).val e z ![u,v] = _
  rw [ha,ddC_apply _ _ hz]
  rfl

/-- Every smooth ρ fails, even without imposing a nef approximation bound.
The lower bound d may be arbitrarily small and positive. -/
theorem weighted_pole_obstruction (hp : IsKahler p) (hs : 0 < s) (hν : 2 ≤ ν)
    (ρ : FunR) {d : ℝ} (hd : 0 < d) :
    let f := fun x ↦ ν * Real.log (poleWeight s x) + (1 - ν) * ρ x
    ¬ ∀ (e : Chart 2 Surface) z, z ∈ e.val.target → e.val.symm z ∉ range exceptional →
      d • metricMatrix p e z ≤ metricMatrix ((2*s) • ambientForm) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) := by
  intro f h
  let A := (ν*s) • baseForm + ((2-ν)*s) • ambientForm
  have hk : IsKahler (A + ddC 2 Surface ((1 - ν) • ρ)) := by
    apply kahler_of_lower_off_exceptional hp hd
    intro e z hz hx
    have h' := h e z hz hx
    rw [weighted_pole_levi hs ν ρ e z hz hx,← metricMatrix_add] at h'
    unfold A
    rw [map_smul,show (ν*s) • baseForm + ((2-ν)*s) • ambientForm + (1 - ν) • ddC 2 Surface ρ =
      (2*s) • ambientForm + (ν • (s • (baseForm - ambientForm)) +
        (1 - ν) • ddC 2 Surface ρ) by module]
    exact h'
  have hm : classOf 2 Surface A ∈ kahlerCone 2 Surface :=
    (mem_kahlerCone_iff 2 Surface A).mpr ⟨_,hk⟩
  have ha := (positive_coefficients _ _ metricMatrix_baseForm metricMatrix_ambientForm
    (ν*s) ((2-ν)*s) hm).2
  exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hν) hs.le)

end KAWA.Ruled
