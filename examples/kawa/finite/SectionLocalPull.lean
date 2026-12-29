module

public import LeanGeometry.Geometry.Kahler.VolumeMonotonicity
public import LeanGeometry.KahlerRicciFlow.LocalMetric
public import LeanGeometry.KahlerRicciFlow.SingularitySet
public import SectionCollapsePullback
import Mathlib.Tactic.Linarith

/-!
# Singular points from a vanishing pullback volume

The reverse implication in KAWA §4.2 for an actual holomorphic map with
a compact Kähler domain. A single injective differential suffices at the
point being tested. The map may have critical points elsewhere.
-/

public section
noncomputable section
namespace KAWA
open Matrix Complex Set Filter IsManifold Function
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {m n : ℕ}
local notation "P" => (Fin m → ℂ)
local notation "Q" => (Fin n → ℂ)

open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] realEuclideanModel_manifold
variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) Y] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ,Fin m → ℂ) ω Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ω X]
  [T2Space Y] [CompactSpace Y] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)} {b : ↥(closedForms m Y)}
  {w : ℝ → ↥(closedForms n X)} {T : ℝ}
local notation "F" => C^ω⟮𝓘(ℂ,P), Y; 𝓘(ℂ,Q), X⟯
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel m) Y (realMetric h)

omit [T2Space Y] [CompactSpace Y] in
private theorem pull_nonneg (hp : IsKahler p) (f : F) (e : Chart m Y)
    {z : P} (hz : z ∈ e.val.target) :
    (metricMatrix (holomorphicPull f p) e z).PosSemidef := by
  let i := achart Q (f (e.val.symm z))
  have hi : f (e.val.symm z) ∈ i.val.source := mem_chart_source _ _
  rw [metricMatrix_holomorphicPull f p e i hz hi]
  exact (metricMatrix_posDef hp i (i.val.map_source hi)).posSemidef.conjTranspose_mul_mul_same _

omit [T2Space Y] [CompactSpace Y] in
private theorem pull_positive (hp : IsKahler p) (f : F) {y : Y}
    (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) :
    let e := achart P y
    (metricMatrix (holomorphicPull f p) e (e.val y)).PosDef := by
  intro e
  let i := achart Q (f y)
  have hy : y ∈ e.val.source := mem_chart_source _ _
  have hi : f (e.val.symm (e.val y)) ∈ i.val.source := by
    rw [e.val.left_inv hy]
    exact mem_chart_source _ _
  have hinj : Injective (fderiv ℂ (i.val ∘ f ∘ e.val.symm) (e.val y)) := by
    intro u v huv
    apply (tangentSpaceCastModel 𝓘(ℂ,P) y).symm.injective
    apply h
    rw [mfderiv,ite_eq_left ((f.contMDiff y).mdifferentiableAt (by simp)),
      ModelWithCorners.range_eq_univ,fderivWithin_univ]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (tangentSpaceCastModel 𝓘(ℂ,Q) (f y)).symm huv
  have hz := e.val.map_source hy
  apply (positive_iff_posDef (metricMatrix_isHermitian _ e hz) (metricMatrix_eval _ e hz)).mp
  intro v hv
  rw [holomorphicPull_eval f p e i hz hi,map_smul]
  exact hp i _ (i.val.map_source hi) _ ((map_ne_zero_iff _ hinj).mpr hv)

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ,P) ω Y] in
private theorem pointwise_order {c d : ↥(closedForms m Y)}
    (e : Chart m Y) {z : P} (hz : z ∈ e.val.target)
    (h : ∀ v : P, c.val e z ![v,I • v] ≤ d.val e z ![v,I • v]) :
    metricMatrix c e z ≤ metricMatrix d e z := by
  rw [← sub_nonneg,nonneg_iff_posSemidef]
  have hh := (metricMatrix_isHermitian d e hz).sub (metricMatrix_isHermitian c e hz)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun v ↦ ?_
  refine Complex.nonneg_iff.mpr ⟨?_,(Complex.conj_eq_iff_im.mp (star_hermitian_pairing hh v v)).symm⟩
  have h' := h v
  rw [metricMatrix_eval _ e hz,metricMatrix_eval _ e hz,mulVec_smul,dotProduct_smul,
    smul_eq_mul,I_mul_im,mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_im] at h'
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]
  linarith


/-- A holomorphic image through a regular point with injective complex differential
has uniformly positive pullback volume. The map is not required to be immersive
on the rest of the domain. -/
private theorem positive_patch_integral (hp : IsKahler p) (hw : IsKahlerRicciFlow p w T)
    (hT : 0 < T) (hb : IsKahler b) (f : F) {y : Y}
    (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y))
    (hy : f y ∉ singularitySet w T) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Ico 0 T, A ≤ topPowerIntegral hb (holomorphicPull f (w t)) := by
  obtain ⟨U,hU,ho,C,_,hC⟩ := scalar_bound_of_notMem_singularitySet hw hy
  obtain ⟨D,hD,hd⟩ := local_metric_of_scalar_upper hp hT C
  have hm := hd w hw U (fun x hx t ht ↦ (le_abs_self _).trans (hC t ht x hx))
  let a := D⁻¹ • holomorphicPull f p
  have hy' : 0 < relativeDet hb a y := by
    let e := achart P y
    have hz := e.val.map_source (show y ∈ e.val.source from mem_chart_source _ _)
    have hm' : (metricMatrix a e (e.val y)).PosDef := by
      unfold a
      rw [metricMatrix_smul]
      exact (pull_positive hp f h).smul (inv_pos.mpr hD)
    rw [relativeDet_chart hb a e (mem_chart_source _ _)]
    exact div_pos (Complex.pos_iff.mp hm'.det_pos).1 (metricMatrix_det_pos hb e hz)
  let c := relativeDet hb a y / 2
  have hc : 0 < c := half_pos hy'
  let W := (f ⁻¹' U) ∩ {z | c < relativeDet hb a z}
  have hw' : IsOpen W :=
    (ho.preimage f.contMDiff.continuous).inter (isOpen_lt continuous_const (continuous_relativeDet hb a))
  have hn : W.Nonempty := ⟨y,hU,half_lt_self hy'⟩
  let : IsFiniteMeasure μ(hb) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : (μ(hb)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hμ : 0 < (μ(hb)).real W :=
    ENNReal.toReal_pos (hw'.measure_pos _ hn).ne' (measure_ne_top _ _)
  refine ⟨(m.factorial : ℝ) * ((μ(hb)).real W * c),
    mul_pos (factorial_pos_real _) (mul_pos hμ hc),?_⟩
  intro t ht
  let q := holomorphicPull f (w t)
  have he : (μ(hb)).real W * c = ∫ z, W.indicator (fun _ ↦ c) z ∂μ(hb) := by
    rw [integral_indicator hw'.measurableSet,setIntegral_const,smul_eq_mul]
  rw [he,topPowerIntegral]
  apply mul_le_mul_of_nonneg_left _ (factorial_pos_real _).le
  apply integral_mono ((integrable_const c).indicator hw'.measurableSet)
    ((continuous_relativeDet hb q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro z
  let e := achart P z
  have hz : z ∈ e.val.source := mem_chart_source _ _
  have hz' := e.val.map_source hz
  have hb' := metricMatrix_det_pos hb e hz'
  rw [relativeDet_chart hb q e hz]
  by_cases hzW : z ∈ W
  · rw [indicator_of_mem hzW]
    refine hzW.2.le.trans ?_
    rw [relativeDet_chart hb a e hz]
    apply div_le_div_of_nonneg_right _ hb'.le
    have ha : (metricMatrix a e (e.val z)).PosDef := by
      have ha' : (metricMatrix a e (e.val z)).PosSemidef := by
        unfold a
        rw [metricMatrix_smul]
        exact (pull_nonneg hp f e hz').smul (inv_pos.mpr hD).le
      apply ha'.posDef_iff_isUnit.mpr
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      have ht' := hc.trans hzW.2
      rw [relativeDet_chart hb a e hz] at ht'
      intro hz₀
      simp [hz₀] at ht'
    refine (Complex.le_def.mp (det_le_det_of_posDef ha (pointwise_order e hz' ?_))).1
    intro v
    let i := achart Q (f z)
    have hi : f (e.val.symm (e.val z)) ∈ i.val.source := by
      rw [e.val.left_inv hz]
      exact mem_chart_source _ _
    change D⁻¹ * (holomorphicPull f p).val e (e.val z) ![v,I • v] ≤
      (holomorphicPull f (w t)).val e (e.val z) ![v,I • v]
    rw [holomorphicPull_eval f _ e i hz' hi,holomorphicPull_eval f _ e i hz' hi,map_smul]
    have hpU : i.val.symm (i.val (f (e.val.symm (e.val z)))) ∈ U := by
      rw [i.val.left_inv hi,e.val.left_inv hz]
      exact hzW.1
    exact (hm t ht i _ (i.val.map_source hi) hpU _).1
  rw [indicator_of_notMem hzW]
  exact div_nonneg (Complex.nonneg_iff.mp
    (pull_nonneg (hw.2.2.choose t ht) f e hz').det_nonneg).1 hb'.le

/-- Vanishing of a top-power integral at a finite time forces singularity at
every immersed point of the holomorphic image. The domain may have arbitrary
dimension. For a positive-dimensional domain this is the smooth-source case
of the vanishing-volume argument in KAWA Theorem 4.5. -/
theorem mem_singularitySet_of_pullback_volume_zero (hp : IsKahler p)
    (hw : IsKahlerRicciFlow p w T) (hT : 0 < T) (hb : IsKahler b) (f : F)
    (hz : Tendsto (fun t ↦ topPowerIntegral hb (holomorphicPull f (w t))) (𝓝[<] T) (𝓝 0))
    {y : Y} (h : Injective (mfderiv 𝓘(ℂ,P) 𝓘(ℂ,Q) f y)) :
    f y ∈ singularitySet w T := by
  by_contra hy
  obtain ⟨A,hA,hB⟩ := positive_patch_integral hp hw hT hb f h hy
  apply (not_lt_of_ge (ge_of_tendsto hz ?_)) hA
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht₀
  exact hB t ⟨le_of_lt ht₀,ht⟩

end KAWA
