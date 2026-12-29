module

public import LeanGeometry.Geometry.Complex.ChartHessian
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Detecting a full-rank differential by holomorphic determinants

For a rectangular derivative `D`, use all square matrices `L ∘ D`. A left
inverse at one point gives a fixed holomorphic determinant nonzero there.
The identity theorem propagates the vanishing on an open set. This avoids
a choice of a particular minor and works also for zero-dimensional sources.
-/

public section
noncomputable section
namespace KAWA.CT
open Set Filter Matrix
open scoped ContDiff Topology

variable {m n : ℕ}
local notation "V(" d ")" => (Fin d → ℂ)

/-- The determinant after applying a fixed linear map to the target. -/
@[expose] def projectedDet (L : V(n) →ₗ[ℂ] V(m)) (D : V(m) →L[ℂ] V(n)) : ℂ :=
  (LinearMap.toMatrix' (L.comp D.toLinearMap)).det

theorem injective_iff_exists_projectedDet_ne_zero (D : V(m) →L[ℂ] V(n)) :
    Function.Injective D ↔ ∃ L : V(n) →ₗ[ℂ] V(m), projectedDet L D ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨L, hL⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    refine ⟨L, ?_⟩
    rw [projectedDet, hL, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · rintro ⟨L, hL⟩ x y he
    apply Matrix.mulVec_injective_of_det_ne_zero hL
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg L he

/-- Analyticity of the determinant by its finite permutation expansion. -/
theorem analyticAt_projectedDet_fderiv {F : V(m) → V(n)} {z : V(m)}
    (hF : ContDiffAt ℂ ω F z) (L : V(n) →ₗ[ℂ] V(m)) :
    AnalyticAt ℂ (fun w ↦ projectedDet L (fderiv ℂ F w)) z := by
  have hD := hF.fderiv_right (m := ω) (by simp)
  have h (i j : Fin m) : ContDiffAt ℂ ω
      (fun w ↦ L (fderiv ℂ F w (Pi.single j 1)) i) z := by
    let R : V(n) →L[ℂ] V(m) := LinearMap.toContinuousLinearMap L
    let q : V(m) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (q.comp R).contDiff.contDiffAt.comp z
      (hD.clm_apply (contDiffAt_const (c := Pi.single j 1)))
  apply ContDiffAt.analyticAt
  simp only [projectedDet, det_apply', LinearMap.toMatrix'_apply]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_prod fun i _ ↦ h (σ i) i)

/-- If a holomorphic differential is injective at some point of a
preconnected set, every point of that set is in the closure of the
injective locus in the ambient coordinate space. -/
theorem mem_closure_injective_fderiv {F : V(m) → V(n)} {U : Set V(m)}
    (hU : IsPreconnected U) (hF : ∀ w ∈ U, ContDiffAt ℂ ω F w)
    {y : V(m)} (hy : y ∈ U) (hi : Function.Injective (fderiv ℂ F y))
    {z : V(m)} (hz : z ∈ U) :
    z ∈ closure {w | Function.Injective (fderiv ℂ F w)} := by
  obtain ⟨L, hL⟩ := (injective_iff_exists_projectedDet_ne_zero _).mp hi
  have hA : AnalyticOnNhd ℂ (fun w ↦ projectedDet L (fderiv ℂ F w)) U :=
    fun w hw ↦ analyticAt_projectedDet_fderiv (hF w hw) L
  refine mem_closure_iff_frequently.mpr fun hbad ↦ hL ?_
  have he : (fun w ↦ projectedDet L (fderiv ℂ F w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hbad] with w hw
    exact by_contra fun h ↦ hw ((injective_iff_exists_projectedDet_ne_zero _).mpr ⟨L, h⟩)
  exact hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU hz he hy

end KAWA.CT
