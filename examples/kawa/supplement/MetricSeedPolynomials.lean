module

public import MetricProfile
public import OpenCoefficient
import all OpenCoefficient
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth coefficient maps for the metric and inverse metric

In a Kähler chart the principal matrix, the first-order forcing and the
spatial derivative of the inverse are polynomial functions of the
inverse metric, the metric and its first spatial derivative. The inverse
metric is an independent variable of the polynomial. This makes all
maps smooth even on inputs far from the positive cone.
-/

public section
noncomputable section
namespace KAWA.OpenDomain
open Matrix Complex KAWA.Cutoff
open scoped Matrix.Norms.Elementwise ContDiff

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "EU" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => Matrix ι ι ℝ
local notation "D" => SourceLinearMap EU Mat

/-- Principal matrix as a real linear function of the inverse metric. -/
def seedPrincipal (L : EU ≃L[ℝ] V) : Mat → M := principalLinear L

omit [Fintype ι] in
theorem seedPrincipal_apply (L : EU ≃L[ℝ] V) (G : Mat) :
    seedPrincipal L G⁻¹ = complexHeatMatrix L G :=
  principalLinear_apply L G

theorem contDiff_seedPrincipal (L : EU ≃L[ℝ] V) : ContDiff ℝ ∞ (seedPrincipal L) :=
  (principalLinear L).contDiff

/-- Inverse, metric and real-coordinate gradient in that order. -/
@[expose] def seedForcing (L : EU ≃L[ℝ] V) (p : Mat × Mat × D) : Mat :=
  inverseQuadratic (p.1,p.2.2.comp L.symm.toContinuousLinearMap)

theorem seedForcing_apply (L : EU ≃L[ℝ] V) (G : Mat) (A : D) :
    seedForcing L (G⁻¹,G,A) = metricHeatSource G (A.comp L.symm.toContinuousLinearMap) := by
  rfl

private theorem smooth_quadratic : ContDiff ℝ ∞ (inverseQuadratic (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [inverseQuadratic, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  fun_prop

theorem contDiff_seedForcing (L : EU ≃L[ℝ] V) : ContDiff ℝ ∞ (seedForcing L) := by
  unfold seedForcing
  apply ContDiff.comp smooth_quadratic
  fun_prop

/-- Differentiate inverse matrices without commuting any factors. -/
@[expose] def seedInverseGradient (p : Mat × Mat × D) : D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ -(p.1 * p.2.2 v * p.1)
      map_add' := by
        intro u v
        rw [map_add,Matrix.mul_add,Matrix.add_mul,neg_add]
      map_smul' := by
        intro r v
        rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,smul_neg] }

theorem seedInverseGradient_apply (p : Mat × Mat × D) (v : EU) :
    seedInverseGradient p v = -(p.1 * p.2.2 v * p.1) := rfl

theorem contDiff_seedInverseGradient :
    ContDiff ℝ ∞ (seedInverseGradient (n := n) (ι := ι)) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [seedInverseGradient_apply,Matrix.neg_apply,Matrix.mul_apply]
  fun_prop

end KAWA.OpenDomain
