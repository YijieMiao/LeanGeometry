module

public import WeightedGradient
public import MetricEvolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A weighted estimate for the geometric heat source

The compact set bounding the arguments of the polynomial is independent
of the Lipschitz constant of the squared-cutoff derivative. This keeps the
dependence on that constant sublinear in the full Hölder norm.
-/

public section
noncomputable section
namespace KAWA.Cutoff
open Matrix Complex Set
open scoped NNReal ENNReal Matrix.Norms.Elementwise
open DifferentialGeometry.Analysis.Schauder

set_option maxSynthPendingDepth 8
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
abbrev SourceLinearMap (Y Z : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := Y →L[ℝ] Z
local notation "Der" => SourceLinearMap V Mat
local notation "d(" i ")" => (Pi.single (i : Fin n) (1 : ℂ))

private def sourceMap (q : Mat × Der) : Mat :=
  -∑ k, ∑ l, q.1 k l •
    (((2 : ℂ)⁻¹ • (q.2 d(l) + I • q.2 (I • d(l)))) *
      (q.1 * ((2 : ℂ)⁻¹ • (q.2 d(k) - I • q.2 (I • d(k))))))

private theorem source_weight (G : Mat) (D : Der) (a : ℝ) :
    a^2 • metricHeatSource G D = sourceMap (G⁻¹, a • D) := by
  simp only [sourceMap, metricHeatSource, smul_apply,
    smul_comm (I : ℂ) a, ← smul_add, ← smul_sub, smul_comm ((2 : ℂ)⁻¹) a,
    Matrix.mul_smul, Matrix.smul_mul, smul_comm (_ : ℂ) (a*a),
    ← mul_smul, sq, smul_neg, Finset.smul_sum]
  rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- Estimate for the Kähler metric source after a squared cutoff. -/
theorem weighted_metric_source (M : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ {S : Set (ParabolicPoint E)} {G : ParabolicPoint E → Mat}
      {D : ParabolicPoint E → Der} {χ : ParabolicPoint E → ℝ} {B L : ℝ≥0},
      (∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ S, ‖D p‖ ≤ M) →
      Controlled (1/2) M S (fun p ↦ (G p)⁻¹) →
      LipschitzOnWith B χ S →
      LipschitzOnWith L (fun p ↦ χ p ^ 2 • D p) S →
      Controlled (1/2) (K*(M + NNReal.sqrt (2*M*(L+B*M)))) S
        (fun p ↦ χ p^2 • metricHeatSource (G p) (D p)) := by
  have hd : ContDiff ℝ 1 (sourceMap (n := n)) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [sourceMap, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    fun_prop
  let W := Metric.closedBall (0 : Mat × Der) (M : ℝ)
  obtain ⟨K,hK⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall (0 : Mat × Der) (M : ℝ))
  have h0 : sourceMap (0 : Mat × Der) = 0 := by simp [sourceMap]
  refine ⟨K,?_⟩
  intro S G D χ B L hχ hD hG hB hL
  have h := half_weight_control hχ hD hB hL
  let F := fun p ↦ ((G p)⁻¹, χ p • D p)
  have hf (p) (hp : p ∈ S) : F p ∈ W := by
    unfold W
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    refine max_le (hG.1 p hp) ?_
    change ‖χ p • D p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hχ p hp).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ p hp).2).trans (hD p hp)
  let C := M + NNReal.sqrt (2*M*(L+B*M))
  have hMC : M ≤ C := le_add_of_nonneg_right zero_le
  simp only [source_weight]
  constructor
  · intro p hp
    have ht := hK.dist_le_mul _ (hf p hp) 0 (Metric.mem_closedBall_self M.coe_nonneg)
    rw [h0,dist_zero_right,dist_zero_right] at ht
    rw [NNReal.coe_mul]
    have hm := Metric.mem_closedBall.mp (hf p hp)
    rw [dist_zero_right] at hm
    exact ht.trans (mul_le_mul_of_nonneg_left (hm.trans (NNReal.coe_le_coe.mpr hMC)) K.coe_nonneg)
  · intro p q
    refine (hK (hf _ p.property) (hf _ q.property)).trans ?_
    rw [Prod.edist_eq, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (max_le (hG.2.mono hMC p q) (h.2 p q)) _

end KAWA.Cutoff
