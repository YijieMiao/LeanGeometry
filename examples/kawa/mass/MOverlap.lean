module

public import MClosed
public import MTransport

/-! # Change of coordinates for the distributional two-form -/

public section
noncomputable section
namespace KAWA.Mass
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

open scoped Distributions
open CT
variable {ι : Type*} [Fintype ι]

private theorem expand_pair (B : Module.Basis ι ℝ V)
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) (r : ℝ) :
    r * A ![v,w] = ∑ i, ∑ j, r * (B.coord i v * B.coord j w) * A ![B i,B j] := by
  let d := LocalRegularization.pair A
  have hv : ∑ i, B.coord i v • B i = v := B.sum_repr v
  have hw : ∑ i, B.coord i w • B i = w := B.sum_repr w
  calc
    r * A ![v,w] = r * d (∑ i, B.coord i v • B i) (∑ j, B.coord j w • B j) := by
      rw [hv, hw, LocalRegularization.pair_apply]
    _ = _ := by
      simp only [d, map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, LocalRegularization.pair_apply, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm (B.coord j w)]

/-- The coefficient of the transformed test includes both tangent factors
and the ratio of metric densities in the two charts. -/
@[expose] def changeTest (hp : IsKahler p) (e f : Chart n X)
    (φ : 𝓓(domain e, ℝ)) (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (l m : V →ₗ[ℝ] ℝ) (v w : V) : 𝓓(domain f, ℝ) :=
  transport e f φ h _ (transport_factor_smooth hp e f φ h l m v w)

private theorem shifted (hp : IsKahler p) (e f : Chart n X)
    (φ : 𝓓(domain e, ℝ)) (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (l m : V →ₗ[ℝ] ℝ) (v w : V) {x : X} (hx : x ∈ e.val.source) (hy : x ∈ f.val.source) :
    normalize hp f (changeTest hp e f φ h l m v w) (f.val x) =
    normalize hp e φ (e.val x) *
      (l (fderiv ℂ (f.val ∘ e.val.symm) (e.val x) v) *
        m (fderiv ℂ (f.val ∘ e.val.symm) (e.val x) w)) := by
  have hn := (mul_pos (modelFactor_pos n) (metricMatrix_det_pos hp f (f.val.map_source hy))).ne'
  rw [normalize_apply, normalize_apply, changeTest, transport_apply e f _ _ _ _ hx hy,
    e.val.left_inv hx]
  generalize (modelFactor n * (metricMatrix p f (f.val x)).det.re) = d at *
  rw [mul_assoc, mul_right_comm (d * _) _ d⁻¹, mul_right_comm d _ d⁻¹, mul_inv_cancel₀ hn,
    one_mul, mul_assoc]

private def atPoint (b : ↥(closedForms n X)) (x : X) : Test n X →ₗ[ℝ] ℝ where
  toFun L := L b x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A probe supported in an overlap is a finite sum of probes in the
second chart. This is an equality before applying any functional. -/
theorem change_probe (hp : IsKahler p) (e f : Chart n X)
    (φ : 𝓓(domain e, ℝ)) (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (B : Module.Basis ι ℝ V) (v w : V) :
    probePair e v w (normalize hp e φ) =
      ∑ i, ∑ j, probePair f (B i) (B j) (normalize hp f
        (changeTest hp e f φ h (B.coord i) (B.coord j) v w)) := by
  refine LinearMap.ext fun b ↦ ContMDiffMap.ext fun x ↦ ?_
  change _ = atPoint b x _
  simp only [map_sum]
  by_cases hy : x ∈ f.val.source
  · by_cases hx : x ∈ e.val.source
    · rw [probePair_apply e v w _ b hx, b.property.2.2 e f (e.val x) (e.val.map_source hx)
        (by rwa [e.val.left_inv hx]) v w, e.val.left_inv hx, expand_pair B]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = probePair f (B i) (B j) _ b x
      rw [probePair_apply f _ _ _ _ hy, shifted hp e f φ h _ _ v w hx hy]
    · rw [probePair_eq_zero e _ _ _ _ hx]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      change probePair f (B i) (B j) _ b x = 0
      rw [probePair_apply f _ _ _ _ hy, normalize_apply, changeTest,
        transport_zero e f _ _ _ _ hx hy, zero_mul, zero_mul]
  · have hz : probePair e v w (normalize hp e φ) b x = 0 := by
      by_cases hx : x ∈ e.val.source
      · have hn : e.val x ∉ tsupport φ := fun hu ↦ hy (by simpa only [e.val.left_inv hx] using h _ hu)
        rw [probePair_apply e _ _ _ _ hx, normalize_apply, image_eq_zero_of_notMem_tsupport hn,
          zero_mul, zero_mul]
      · exact probePair_eq_zero _ _ _ _ _ hx
    rw [hz]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      probePair_eq_zero f _ _ _ b hy

theorem chartCurrent_overlap (hp : IsKahler p)
    (T : Test n X →ₗ[ℝ] ℝ) (hT : ∀ L ∈ tests n X, 0 ≤ T L) (e f : Chart n X)
    (φ : 𝓓(domain e, ℝ)) (h : ∀ z ∈ tsupport φ, e.val.symm z ∈ f.val.source)
    (B : Module.Basis ι ℝ V) (v w : V) :
    (chartCurrent hp e T hT).act φ ![v,w] =
      ∑ i, ∑ j, (chartCurrent hp f T hT).act
        (changeTest hp e f φ h (B.coord i) (B.coord j) v w) ![B i,B j] := by
  simpa only [chartCurrent_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sum]
    using congrArg T (change_probe hp e f φ h B v w)

end KAWA.Mass
