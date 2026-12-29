module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Testing a closed two-form in an open chart

Integration by parts moves each directional derivative onto its
coefficient. The test and its derivatives have support in the chart,
so no regularity of the coefficients outside it is required.
-/

public section
namespace KAWA.Mass
open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [FiniteDimensional ℝ E] in
private theorem test_mul_integrable (φ : 𝓓(Ω, ℝ)) (g : E → ℝ)
    (hg : ∀ z ∈ Ω, ContinuousAt g z) :
    Integrable (fun z => φ z * g z) μ := by
  have hc : Continuous (fun z => φ z * g z) :=
    (φ.contDiff.continuous.continuousOn.mul (show ContinuousOn g Ω from
      fun z hz => (hg z hz).continuousWithinAt)).continuous_of_tsupport_subset Ω.isOpen
        (tsupport_mul_subset_left.trans φ.tsupport_subset)
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- A smooth two-form closed on an open set is closed when paired
with compactly supported smooth scalar tests there. -/
theorem closed_test_zero (a : E → (E [⋀^Fin 2]→L[ℝ] ℝ))
    (ha : ∀ z ∈ Ω, ContDiffAt ℝ ∞ a z ∧ extDeriv a z = 0)
    (φ : 𝓓(Ω, ℝ)) (v : Fin 3 → E) :
    ∑ i : Fin 3, (-1 : ℝ) ^ i.val *
      (∫ z, (TestFunction.lineDerivCLM ℝ (v i) φ : 𝓓(Ω, ℝ)) z * a z (i.removeNth v) ∂μ) = 0 := by
  let g (i : Fin 3) (z : E) := a z (i.removeNth v)
  have hg (i : Fin 3) (z : E) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (g i) z :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.contDiffAt.comp z
      (ha z hz).1
  have hd (i : Fin 3) : Integrable (fun z => φ z * fderiv ℝ (g i) z (v i)) μ :=
    test_mul_integrable μ φ _ fun z hz =>
      ((hg i z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hpart (i : Fin 3) :
      (∫ z, φ z * fderiv ℝ (g i) z (v i) ∂μ) =
        -∫ z, (TestFunction.lineDerivCLM ℝ (v i) φ : 𝓓(Ω, ℝ)) z * a z (i.removeNth v) ∂μ := by
    have htest := test_mul_integrable μ (TestFunction.lineDerivCLM ℝ (v i) φ) (g i)
      (fun z hz => (hg i z hz).continuousAt)
    simp_rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top] at htest ⊢
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable htest (hd i)
      (test_mul_integrable μ φ (g i) fun z hz => (hg i z hz).continuousAt)
      (fun z _ => φ.contDiff.differentiable (by simp) z)
      (fun z hz => (hg i z (φ.tsupport_subset hz)).differentiableAt (by simp))
  have hz : (∫ z, ∑ i : Fin 3, (-1 : ℝ) ^ i.val * (φ z * fderiv ℝ (g i) z (v i)) ∂μ) = 0 := by
    rw [← integral_zero E ℝ]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    simp_rw [mul_left_comm ((-1 : ℝ) ^ _) (φ z), ← Finset.mul_sum]
    by_cases hz : z ∈ Ω
    · have he := extDeriv_apply ((ha z hz).1.differentiableAt (by simp)) v
      rw [(ha z hz).2] at he
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
      exact mul_eq_zero_of_right _ he.symm
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), zero_mul]
  rw [integral_finsetSum _ (fun i _ => (hd i).const_mul _)] at hz
  simp only [integral_const_mul, hpart, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hz
  exact hz

end KAWA.Mass
