module

public import YScale
public import YStrict

/-! # Stability of upper tests for uniformly convergent Monge–Ampère potentials -/

public section
noncomputable section
namespace KAWA.Yau
open KAWA.Mass
open MeasureTheory DifferentialGeometry Filter Set Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Matrix.Norms.Elementwise Topology Manifold ContDiff ComplexOrder MatrixOrder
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

/-- Comparison at a local maximum, in an arbitrary holomorphic chart. -/
theorem compare_at_contact (p : ↥(closedForms n X)) (u g : FunR) (x : X)
    (h : IsLocalMax (⇑(u-g)) x)
    (d : Chart n X) (hx : x ∈ d.val.source) :
    metricMatrix (p + ddC n X u) d (d.val x) ≤ metricMatrix (p + ddC n X g) d (d.val x) := by
  let e := achart V x
  have hx' : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx'
  have hh : metricMatrix (p + ddC n X u) e (e.val x) ≤
      metricMatrix (p + ddC n X g) e (e.val x) := by
    have he : p + ddC n X u = p + ddC n X g + ddC n X (u-g) := by
      rw [map_sub]; abel
    rw [he,metricMatrix_add,metricMatrix_ddC (u-g) e hz]
    exact add_le_of_nonpos_right (smooth_maximum (u-g).contMDiff h).1
  have hy : d.val.symm (d.val x) ∈ e.val.source := by rwa [d.val.left_inv hx]
  rw [metricMatrix_change _ d e (d.val.map_source hx) hy,
    metricMatrix_change (p + ddC n X g) d e (d.val.map_source hx) hy, d.val.left_inv hx]
  apply Matrix.le_iff.mpr
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp hh).conjTranspose_mul_mul_same _

/-- The point of contact may vary with the approximating solution. Neither
differentiability of the limit nor convergence of second derivatives enters. -/
theorem strict_upper (hp : IsKahler p) (u : ℕ → FunR) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (hq : ∀ i, IsKahler (p + ddC n X (u i))) (δ : ℝ)
    (hl : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      δ • metricMatrix p e z ≤ metricMatrix (p + ddC n X (u i)) e z)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : FunR) (x : X) (hx : ∀ᶠ y in 𝓝[≠] x, f y - g y < f x - g x) :
    D x ≤ relativeDet hp (p + ddC n X g) x ∧
    δ • metricMatrix p (achart V x) (chartAt V x x) ≤
      metricMatrix (p + ddC n X g) (achart V x) (chartAt V x x) := by
  have ht' : TendstoUniformly (fun i ↦ ⇑(u i - g)) (fun y ↦ f y - g y) atTop := by
    rw [Metric.tendstoUniformly_iff] at ht ⊢
    refine fun ε hε ↦ (ht ε hε).mono fun i hi y ↦ ?_
    change dist (f y - g y) (u i y - g y) < ε
    rw [dist_sub_right]
    exact hi y
  obtain ⟨v,hv,hm⟩ := strict_max_limit x (fun i ↦ ⇑(u i - g)) (fun y ↦ f y - g y)
    (fun i ↦ (u i - g).contMDiff.continuous) (hf.sub g.contMDiff.continuous) ht' hx
  have he (i : ℕ) : p + ddC n X g + ddC n X (u i - g) = p + ddC n X (u i) := by
    rw [map_sub]; abel
  constructor
  · refine le_of_tendsto_of_tendsto (hd x v hv)
      (((continuous_relativeDet hp (p + ddC n X g)).tendsto x).comp hv) ?_
    filter_upwards [hm] with i hi
    change relativeDet hp (p + ddC n X (u i)) (v i) ≤ relativeDet hp (p + ddC n X g) (v i)
    rw [← he i]
    exact density_le_at_max hp _ (by rw [he i]; exact hq i) hi
  let e := achart V x
  have he' : x ∈ e.val.source := mem_chart_source V x
  have hc (b : ↥(closedForms n X)) :
      Tendsto (fun i ↦ metricMatrix b e (e.val (v i))) atTop (𝓝 (metricMatrix b e (e.val x))) :=
    (metricMatrix_smooth b e (e.val.map_source he')).continuousAt.tendsto.comp
      ((e.val.continuousAt he').tendsto.comp hv)
  refine le_of_tendsto_of_tendsto ((hc p).const_smul δ) (hc (p + ddC n X g)) ?_
  filter_upwards [hm, hv.eventually (e.val.open_source.mem_nhds he')] with i hi hy
  exact (hl i e _ (e.val.map_source hy)).trans (compare_at_contact p (u i) g (v i) hi e hy)

end KAWA.Yau
