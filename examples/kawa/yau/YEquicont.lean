module

public import YPath
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Equicontinuity from uniform approximation by continuous kernels -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
attribute [local instance] realEuclideanModel_manifold
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)

/-- At each accuracy a single continuous kernel is allowed for the entire
family. No equicontinuity of the kernels as accuracy varies is needed. -/
theorem equicontinuous_of_kernel (hp : IsKahler p) (u : ℕ → FunR) (C : ℝ)
    (hb : ∀ i x, |u i x| ≤ C)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ K : X → X → ℝ, Continuous K.uncurry ∧
      ∀ i x, |u i x - ∫ y, K x y * u i y ∂μ(hp)| ≤ ε) :
    Equicontinuous (fun i ↦ (u i : X → ℝ)) := by
  let : IsFiniteMeasure μ(hp) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  let r := ε/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK,h⟩ := ha r hr
  let M := μ(hp).real univ
  have hM : 0 ≤ M := measureReal_nonneg
  let δ := r / (|C| * M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ * |C| * M ≤ r := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (div_mul_cancel₀ r (by positivity))
  have hk (x : X) : Continuous (K x) :=
    hK.comp (continuous_const.prodMk continuous_id)
  have ho : IsOpen {z : X × X | |K x z.2 - K z.1 z.2| < δ} :=
    isOpen_lt (((hk x).comp continuous_snd).sub hK).abs continuous_const
  obtain ⟨s,t,hs,_,hx,ht,hst⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) isCompact_univ ho (by
      rintro ⟨y,z⟩ ⟨hy,_⟩
      change y = x at hy
      change |K x z - K y z| < δ
      rwa [hy, sub_self,abs_zero])
  filter_upwards [hs.mem_nhds (hx (mem_singleton _))] with y hy
  intro i
  have hi (z : X) : Integrable (fun y ↦ K z y * u i y) μ(hp) := integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    ((hk z).mul (u i).contMDiff.continuous)
  have he : |(∫ z, K x z * u i z ∂μ(hp)) - ∫ z, K y z * u i z ∂μ(hp)| ≤ r := by
    rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ * |C|) ?_).trans hsmall
    refine Eventually.of_forall fun z ↦ ?_
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    have hh : |K x z - K y z| < δ := hst (show (y,z) ∈ s ×ˢ t from ⟨hy,ht (mem_univ _)⟩)
    exact mul_le_mul hh.le ((hb i z).trans (le_abs_self _)) (abs_nonneg _) hδ.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  have hx' := abs_le.mp (h i x)
  have hy' := abs_le.mp (h i y)
  have hz := abs_le.mp he
  unfold r at hx' hy' hz
  constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2,hz.1,hz.2,hε]

end KAWA.Yau
