module

public import MetricSeedPolynomials

/-!
# Homogeneity of the metric heat source under a squared cutoff

The identity holds for arbitrary arguments, including a zero cutoff
and a first argument unrelated to the second. In particular the
extension uses no division by the cutoff near its support boundary.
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
local notation "D" => SourceLinearMap EU Mat

/-- A single weighted derivative is supplied to each of the two
derivative slots in the source. -/
@[expose] def seedWeightedForcing (L : EU ≃L[ℝ] V) (p : (Mat × Mat × ℝ) × D) : Mat :=
  seedForcing L (p.1.1,p.1.2.1,p.2)

theorem contDiff_seedWeightedForcing (L : EU ≃L[ℝ] V) :
    ContDiff ℝ ∞ (seedWeightedForcing L) := by
  unfold seedWeightedForcing
  apply ContDiff.comp (contDiff_seedForcing L)
  fun_prop

theorem seedWeightedForcing_eq (L : EU ≃L[ℝ] V) (y u : Mat) (c : ℝ) (w : D) :
    c^2 • seedForcing L (y,u,w) = seedWeightedForcing L ((y,u,c),c • w) := by
  simp only [seedWeightedForcing,seedForcing,inverseQuadratic,
    ContinuousLinearMap.comp_apply,smul_apply,smul_comm (I : ℂ) c,← smul_add,← smul_sub,
    smul_comm ((2 : ℂ)⁻¹) c,Matrix.mul_smul,Matrix.smul_mul,smul_comm (_ : ℂ) (c*c),
    ← mul_smul,sq,smul_neg,Finset.smul_sum]

end KAWA.OpenDomain
