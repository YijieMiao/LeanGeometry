module

public import SectionWeightedExample
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Ring

/-! # Transporting the counterexample to another smooth representative

A smooth change of potential preserves the finite germs, the polar set,
and integrability against every smooth volume. The weighted transformation
uses the same smooth adjustment for all approximants. All differentiations
are made strictly off the exceptional section.
-/

public section
noncomputable section
namespace KAWA.Ruled
open Set Filter IsManifold Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexOrder MatrixOrder
local notation "V" => (Fin 2 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ,V), Surface; 𝓘(ℝ,ℝ), ℝ⟯
variable {p q : ↥(closedForms 2 Surface)} {s ν : ℝ}
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
open MeasureTheory
private local instance : MeasurableSpace Surface := borel Surface

/-- Make the prescribed change in representative without losing the
nonpositivity normalization. -/
theorem nonpositive_change {β : ↥(closedForms 2 Surface)}
    (h : classOf 2 Surface q = classOf 2 Surface β) :
    ∃ u : FunR, q = β + ddC 2 Surface u ∧ ∀ x, u x ≤ 0 := by
  obtain ⟨v,hv⟩ := (class_eq_iff 2 Surface q β).mp h
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn v.contMDiff.continuous.continuousOn
  have h0 : ddC 2 Surface (ContMDiffMap.const C) = 0 :=
    ddC_zero_of_locally_constant _ (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  refine ⟨v - ContMDiffMap.const C,by rw [map_sub,h0,sub_zero,hv],?_⟩
  intro x
  change v x - C ≤ 0
  exact sub_nonpos.mpr ((le_abs_self _).trans (by simpa using hC x (mem_univ _)))

/-- A smooth nonpositive shift preserves all the analytic conditions of
the normalized barrier, with the real formula valid locally away from E. -/
theorem shifted_pole_properties (hp : IsKahler p) (hs : 0 < s)
    (u : FunR) (hu : ∀ x, u x ≤ 0) :
    let ψ := fun x ↦ poleLog s x + (u x : WithBot ℝ)
    UpperSemicontinuous ψ ∧ (∀ x, ψ x ≤ 0) ∧
    (∀ x, ψ x = ⊥ ↔ x ∈ range exceptional) ∧
    (∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x) ∧
    (∀ Θ : PositiveVolume 2 Surface,
      Integrable (fun x ↦ (ψ x).unbotD 0) (positiveVolumeMeasure hp Θ) ∧
      ∀ᵐ x ∂positiveVolumeMeasure hp Θ, ψ x ≠ ⊥) ∧
    ∀ x ∉ range exceptional, ∀ᶠ y in 𝓝 x, (ψ y).unbotD 0 = Real.log (poleWeight s y) + u y := by
  intro ψ
  have he (x : Surface) : ψ x = ⊥ ↔ x ∈ range exceptional := by
    simp only [ψ,WithBot.add_eq_bot,WithBot.coe_ne_bot,or_false,poleLog_bot_iff hs]
  have hr (y : Surface) (hy : y ∉ range exceptional) :
      ψ y = (↑(Real.log (poleWeight s y) + u y) : WithBot ℝ) := by
    rw [WithBot.coe_add,← poleLog_eq hs hy]
  have hn (x : Surface) (hx : x ∉ range exceptional) :
      ∀ᶠ y in 𝓝 x, ψ y = (↑(Real.log (poleWeight s y) + u y) : WithBot ℝ) :=
    (embedding_exceptional.isClosed_range.isOpen_compl.eventually_mem hx).mono hr
  have ha (x : Surface) (hx : x ∉ range exceptional) :
      ∀ᶠ y in 𝓝 x, (ψ y).unbotD 0 = Real.log (poleWeight s y) + u y :=
    (hn x hx).mono fun y hy ↦ by rw [hy,WithBot.unbotD_coe]
  refine ⟨?_,?_,he,?_,?_,ha⟩
  · apply ((continuous_singularExp_iff _).mp ?_).1
    apply ((poleWeight_continuous hs).mul u.contMDiff.continuous.rexp).congr
    intro x
    have h := singularExp_shift (poleLog s x) (-u x)
    rw [neg_neg,singularExp_poleLog hs] at h
    exact h.symm
  · intro x
    have hh : (u x : WithBot ℝ) ≤ 0 := WithBot.coe_le_coe.mpr (hu x)
    exact add_nonpos (poleLog_nonpos hs x) hh
  · intro x hx
    have h := mt (he x).mpr hx
    have hd := (poleLog_smooth_off hs h).1.add (u.contMDiff x)
    exact ⟨(WithBot.continuous_coe.continuousAt.comp hd.continuousAt).congr_of_eventuallyEq
      (hn x h),hd.congr_of_eventuallyEq (ha x h)⟩
  intro Θ
  let : IsFiniteMeasure (positiveVolumeMeasure hp Θ) := positiveVolumeMeasure_isFiniteMeasure hp Θ
  let : BorelSpace Surface := ⟨rfl⟩
  have hx : ∀ᵐ x ∂positiveVolumeMeasure hp Θ, x ∉ range exceptional :=
    (poleWeight_ae_pos hp Θ hs).mono fun _ h ↦ (poleWeight_pos_iff hs _).mp h
  refine ⟨?_,hx.mono fun x h ↦ mt (he x).mp h⟩
  apply ((poleWeight_log_integrable hp Θ hs).add
    (u.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).congr
  filter_upwards [hx] with y hy
  rw [hr y hy,WithBot.unbotD_coe]
  rfl

/-- The weighted Hessian transforms by replacing ρ by ρ minus the
change of potential. The assertion is local and uses no value at a pole. -/
theorem shifted_weighted_levi {β : ↥(closedForms 2 Surface)} (hs : 0 < s) (u : FunR)
    (he : (2*s) • ambientForm = β + ddC 2 Surface u) (ν : ℝ) (ρ : FunR)
    (e : Chart 2 Surface) (z : V) (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∉ range exceptional) :
    let ψ := fun x ↦ poleLog s x + (u x : WithBot ℝ)
    let f := fun x ↦ ν * (ψ x).unbotD 0 + (1 - ν) * ρ x
    let g := fun x ↦ ν * Real.log (poleWeight s x) + (1 - ν) * (ρ - u) x
    metricMatrix β e z + leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) =
      metricMatrix ((2*s) • ambientForm) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ (g ∘ e.val.symm)) z) := by
  intro ψ f g
  let B := ν • (s • (baseForm - ambientForm)) + (1 - ν) • ddC 2 Surface (ρ - u)
  have hB : leviMatrix (fderiv ℝ (fderiv ℝ (g ∘ e.val.symm)) z) = metricMatrix B e z :=
    weighted_pole_levi hs ν (ρ-u) e z hz hx
  have hψ : ContDiffAt ℝ 2 ((Real.log ∘ poleWeight s) ∘ e.val.symm) z := by
    let : IsManifold 𝓘(ℝ,V) ∞ Surface := real_smooth_manifold
    have h' := subset_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) e.property
    exact (contMDiffAt_iff_contDiffAt.mp (((poleLog_smooth_off hs hx).1).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas h' hz))).of_le (by simp)
  have hg : ContDiffAt ℝ 2 (g ∘ e.val.symm) z :=
    (contDiffAt_const.mul hψ).add
      (contDiffAt_const.mul ((smooth_in_chart (ρ-u) e hz).of_le (by simp)))
  have hu : ContDiffAt ℝ 2 (u ∘ e.val.symm) z := (smooth_in_chart u e hz).of_le (by simp)
  have hgu : ContDiffAt ℝ 2 (g ∘ e.val.symm + u ∘ e.val.symm) z := hg.add hu
  have hf : f ∘ e.val.symm =ᶠ[𝓝 z] g ∘ e.val.symm + u ∘ e.val.symm := by
    filter_upwards [(e.val.continuousAt_symm hz).tendsto.eventually
      (embedding_exceptional.isClosed_range.isOpen_compl.eventually_mem hx)] with y hy
    dsimp only [f,ψ,g,Function.comp_apply,Pi.add_apply]
    rw [poleLog_eq hs hy,← WithBot.coe_add,WithBot.unbotD_coe]
    change ν * (Real.log (poleWeight s (e.val.symm y)) + u (e.val.symm y)) +
      (1 - ν) * ρ (e.val.symm y) = ν * Real.log (poleWeight s (e.val.symm y)) +
      (1 - ν) * (ρ (e.val.symm y) - u (e.val.symm y)) + u (e.val.symm y)
    ring
  have hfB : leviMatrix (fderiv ℝ (fderiv ℝ (f ∘ e.val.symm)) z) =
      metricMatrix (B + ddC 2 Surface u) e z := by
    rw [(hf.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    symm
    refine metricMatrix_eq_of_eval _ _ fun v w ↦ ?_
    rw [dotProduct_leviMatrix,← extDeriv_dC_eq hgu,extDeriv_dC_add hg hu]
    change B.val e z ![v,w] + (ddC 2 Surface u).val e z ![v,w] = _
    rw [metricMatrix_eval _ _ hz,← hB,dotProduct_leviMatrix,← extDeriv_dC_eq hg,
      ddC_apply _ _ hz]
    rfl
  rw [hfB,hB,he,metricMatrix_add B,metricMatrix_add β,add_comm (metricMatrix B e z),add_assoc]

end KAWA.Ruled
