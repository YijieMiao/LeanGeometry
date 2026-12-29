module

public import CTResolvedMass
public import RDensity
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # Signed top powers in complex parameter coordinates

The density uses only the parametrization into the ambient manifold and
the ambient representative. The auxiliary Euclidean norm is used for
integration. The complex derivative uses the original chart norm.
-/

public section
noncomputable section
namespace KAWA.CT
open Filter Set Matrix IsManifold
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "e" => euclideanModelEquiv m

@[expose] def realChange (τ : P → P) (z : E) : E := e (τ ((e).symm z))

theorem realChange_det {τ : P → P} {z : E} (h : DifferentiableAt ℂ τ ((e).symm z)) :
    |(fderiv ℝ (realChange τ) z).det| =
      Complex.normSq (LinearMap.toMatrix' (fderiv ℂ τ ((e).symm z)).toLinearMap).det := by
  let L := fderiv ℂ τ ((e).symm z)
  have hd := (e).hasFDerivAt.comp z ((h.hasFDerivAt.restrictScalars ℝ).comp z (e).symm.hasFDerivAt)
  rw [show fderiv ℝ (realChange τ) z = _ from hd.fderiv, LinearMap.det_toMatrix']
  change |LinearMap.det ((e).toLinearEquiv.toLinearMap ∘ₗ
    (L.toLinearMap.restrictScalars ℝ) ∘ₗ (e).toLinearEquiv.symm.toLinearMap)| = _
  rw [LinearMap.det_conj,LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
    abs_of_nonneg (Complex.normSq_nonneg _)]

theorem realChange_diff {τ : P → P} {z : E} (h : DifferentiableAt ℂ τ ((e).symm z)) :
    DifferentiableAt ℝ (realChange τ) z :=
  (e).differentiableAt.comp z ((h.restrictScalars ℝ).comp z (e).symm.differentiableAt)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Parameter density before the factor m!. Independent of a resolution. -/
@[expose] def paramTop (α : ↥(closedForms n X)) (g : P → X) (z : E) : ℝ :=
  let w := (e).symm z
  let i := achart Q (g w)
  let L := LinearMap.toMatrix' (fderiv ℂ (i.val ∘ g) w).toLinearMap
  modelFactor m * (Lᴴ * metricMatrix α i (i.val (g w)) * L).det.re

private theorem congruence_det (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (H : Matrix (Fin n) (Fin n) ℂ) :
    ((B*A)ᴴ * H * (B*A)).det.re = Complex.normSq A.det * (Bᴴ * H * B).det.re := by
  have he : ((B*A)ᴴ * H * (B*A)).det =
      (Complex.normSq A.det : ℂ) * (Bᴴ * H * B).det := by
    rw [conjTranspose_mul, Matrix.mul_assoc Aᴴ, Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc (Bᴴ * H),
      Matrix.det_mul, Matrix.det_mul, det_conjTranspose,Complex.star_def,
      Complex.normSq_eq_conj_mul_self]
    ac_rfl
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯

theorem paramTop_change (α : ↥(closedForms n X)) (f : F) (a : Y)
    {g : P → X} {τ : P → P} {z : E}
    (hd : DifferentiableAt ℂ τ ((e).symm z))
    (ht : τ ((e).symm z) ∈ (chartAt P a).target)
    (hg : g =ᶠ[𝓝 ((e).symm z)] (f ∘ (chartAt P a).symm) ∘ τ) :
    paramTop α g z = |(fderiv ℝ (realChange τ) z).det| *
      (modelFactor m * (metricMatrix (holomorphicPull f α) (achart P a)
        ((e).symm (realChange τ z))).det.re) := by
  let w := (e).symm z
  let i := achart Q (g w)
  have he : g w = f ((chartAt P a).symm (τ w)) := hg.eq_of_nhds
  have hi : f ((achart P a).val.symm (τ w)) ∈ i.val.source := by
    change f ((chartAt P a).symm (τ w)) ∈ _
    rw [← he]
    exact mem_chart_source _ _
  have hf := (contDiffAt_holomorphic_chart f (achart P a) i ht hi).differentiableAt
    (by simp)
  have hc : fderiv ℂ (i.val ∘ g) w =
      (fderiv ℂ (i.val ∘ f ∘ (chartAt P a).symm) (τ w)).comp (fderiv ℂ τ w) :=
    (hg.fun_comp i.val).fderiv_eq.trans (fderiv_comp w hf hd)
  change modelFactor m * ((LinearMap.toMatrix' (fderiv ℂ (i.val ∘ g) w).toLinearMap)ᴴ *
    metricMatrix α i (i.val (g w)) * LinearMap.toMatrix' (fderiv ℂ (i.val ∘ g) w).toLinearMap).det.re = _
  have hcomp (B : P →L[ℂ] Q) (A : P →L[ℂ] P) :
      (B.comp A).toLinearMap = B.toLinearMap.comp A.toLinearMap := rfl
  rw [hc, hcomp, LinearMap.toMatrix'_comp, congruence_det,
    realChange_det hd, realChange, ContinuousLinearEquiv.symm_apply_apply,
    metricMatrix_holomorphicPull f α (achart P a) i ht hi, he, mul_left_comm]
  rfl

end KAWA.CT
