module

public import SectionLocalRegular
public import RuledCorrection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A vanishing period forces singularities along the exceptional section

Restrict the initial metric to the embedded projective line. In dimension one
its relative determinant is the ratio of the two metric coefficients.
Integrate the local lower bound over a fixed open subset with positive measure.
-/

public section
noncomputable section
namespace KAWA
open Set Filter Complex MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

section Curve

attribute [local instance] realEuclideanModel_manifold
local notation "L" => (Fin 1 → ℂ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace L Y]
  [IsManifold 𝓘(ℂ, L) ω Y] [T2Space Y] [CompactSpace Y]
  {b : ↥(closedForms 1 Y)}

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

private theorem area_lower_of_local_comparison (hb : IsKahler b)
    {U : Set Y} (ho : IsOpen U) (hne : U.Nonempty) {D : ℝ} (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ↥(closedForms 1 Y), IsKahler q →
      (∀ (e : Chart 1 Y) z, z ∈ e.val.target → e.val.symm z ∈ U → ∀ v : L,
        D * b.val e z ![v,I • v] ≤ q.val e z ![v,I • v]) →
      A ≤ topPowerIntegral hb q := by
  let μ := riemannianVolumeMeasure (realEuclideanModel 1) Y (realMetric hb)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hμ : 0 < μ.real U :=
    ENNReal.toReal_pos (ho.measure_pos μ hne).ne' (measure_ne_top _ _)
  refine ⟨μ.real U * D,mul_pos hμ hD,?_⟩
  intro q hq hc
  have hi : Integrable (U.indicator (fun _ ↦ D)) μ :=
    (integrable_const D).indicator ho.measurableSet
  have hj : Integrable (relativeDet hb q) μ :=
    (continuous_relativeDet hb q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : μ.real U * D = ∫ y, U.indicator (fun _ ↦ D) y ∂μ := by
    rw [integral_indicator ho.measurableSet,setIntegral_const,smul_eq_mul]
  rw [he,topPowerIntegral,Nat.factorial_one,Nat.cast_one,one_mul]
  apply integral_mono hi hj
  intro y
  let e := achart L y
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hy
  rw [relativeDet_chart hb q e hy]
  by_cases h : y ∈ U
  · rw [indicator_of_mem h,le_div_iff₀ (metricMatrix_det_pos hb e hz),
      Matrix.det_fin_one,Matrix.det_fin_one]
    let v : L := Pi.single 0 1
    have hq' := hc e _ hz (by rwa [e.val.left_inv hy]) v
    have hle := div_le_div_of_nonneg_right hq' (show (0 : ℝ) ≤ 2 by norm_num)
    rw [mul_div_assoc] at hle
    simpa [metricMatrix,v] using hle
  rw [indicator_of_notMem h]
  exact div_nonneg (metricMatrix_det_pos hq e hz).le (metricMatrix_det_pos hb e hz).le

end Curve

namespace Ruled
open Blowup

variable {p : ↥(closedForms 2 Surface)} {w : ℝ → ↥(closedForms 2 Surface)}

/-- On either section, collapse of its area forces every point of the section
to be singular. Comparison on an arbitrarily small open patch suffices. -/
theorem section_subset_singularitySet_of_period_zero (hp : IsKahler p)
    {T : ℝ} (hT : 0 < T) (hw : IsKahlerRicciFlow p w T) (j : Bool)
    (hz : Tendsto (fun t ↦ period j (w t)) (𝓝[<] T) (𝓝 0)) :
    range (sectionMap j) ⊆ singularitySet w T := by
  rintro _ ⟨x,rfl⟩
  by_contra h
  obtain ⟨U,hx,ho,C,_,hC⟩ := scalar_bound_of_notMem_singularitySet hw h
  obtain ⟨D,hD,hd⟩ := local_metric_of_scalar_upper hp hT C
  have hm := hd w hw U (fun y hy t ht ↦ (le_abs_self _).trans (hC t ht y hy))
  have hv := ho.preimage (sectionMap_embedding j).continuous
  have hb := restrictForm_kahler j p hp
  obtain ⟨A,hA,ha⟩ := area_lower_of_local_comparison hb hv ⟨x,hx⟩ (inv_pos.mpr hD)
  have hle : A ≤ (0 : ℝ) := by
    apply ge_of_tendsto hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
    have ht' : t ∈ Ico 0 T := ⟨le_of_lt ht₀,ht⟩
    rw [period,topPowerIntegral_independent Sphere.fubiniStudy_kahler hb]
    apply ha _ (restrictForm_kahler j (w t) (hw.2.2.choose t ht'))
    intro e z _ hy v
    change sectionMap j (e.val.symm z) ∈ U at hy
    rw [sectionMap_symm] at hy
    rw [restrictForm_eval,restrictForm_eval,map_smul]
    exact (hm t ht' _ _ (by rw [target_eq]; trivial) hy (axis v)).1
  exact (not_lt_of_ge hle) hA

/-- The period computation is independent of the choice of maximal solution. -/
theorem exceptional_period_zero (hp : IsKahler p)
    (hc : classOf 2 Surface p = (4 : ℝ) • a - b)
    (hw : IsForwardMaximal p w (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    Tendsto (fun t ↦ period false (w t)) (𝓝[<] (1 / (2 * Real.pi))) (𝓝 0) := by
  let T := 1 / (2 * Real.pi)
  have hT : 0 < T := one_div_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hc' : classOf 2 Surface p = (4 : ℝ) • a + (-1 : ℝ) • b := by
    rw [neg_one_smul,← sub_eq_add_neg,hc]
  have hf : Continuous (fun t : ℝ ↦ 1 - 2 * Real.pi * t) := by fun_prop
  have he : 1 - 2 * Real.pi * T = 0 := by
    rw [show T = 1 / (2 * Real.pi) from rfl,mul_div_cancel₀ _
      (mul_ne_zero two_ne_zero Real.pi_ne_zero),sub_self]
  have ht : Tendsto (fun t ↦ 1 - 2 * Real.pi * t) (𝓝[<] T) (𝓝 0) := by
    simpa only [he] using (hf.tendsto T).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  have hk := (hw.2.1.class_eq hp (le_of_lt ht₀)
    ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht)).trans (ray hp hc' t)
  rw [(periods hk).1]
  ring

/-- Theorem 4.5 in the setting of Example 4.2. Every point of the exceptional
curve is singular. This implication uses no identification of the null locus. -/
theorem exceptional_subset_singularitySet (hp : IsKahler p)
    (hc : classOf 2 Surface p = (4 : ℝ) • a - b)
    (hw : IsForwardMaximal p w (ENNReal.ofReal (1 / (2 * Real.pi)))) :
    range exceptional ⊆ singularitySet w (1 / (2 * Real.pi)) := by
  have hT : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (mul_pos two_pos Real.pi_pos)
  exact section_subset_singularitySet_of_period_zero hp hT
    ((isKahlerRicciFlowOn_ofReal_iff hT).mp hw.2.1) false (exceptional_period_zero hp hc hw)

end Ruled
end KAWA
