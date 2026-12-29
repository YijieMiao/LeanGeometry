module

public import YContact

/-! # A lower test in a single fixed chart -/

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

/-- The smooth test may have a positive form only in a neighborhood of
the touching point. No positivity away from this neighborhood is needed. -/
theorem strict_lower (hp : IsKahler p) (u : ℕ → FunR) (f : X → ℝ) (hf : Continuous f)
    (ht : TendstoUniformly (fun i ↦ ⇑(u i)) f atTop)
    (D : X → ℝ)
    (hd : ∀ x (v : ℕ → X), Tendsto v atTop (𝓝 x) →
      Tendsto (fun i ↦ relativeDet hp (p + ddC n X (u i)) (v i)) atTop (𝓝 (D x)))
    (g : FunR) (x : X) (hx : ∀ᶠ y in 𝓝[≠] x, g y - f y < g x - f x)
    (hpos : ∀ᶠ y in 𝓝 x, (metricMatrix (p + ddC n X g) (achart V x) (chartAt V x y)).PosDef) :
    relativeDet hp (p + ddC n X g) x ≤ D x := by
  have ht' : TendstoUniformly (fun i ↦ ⇑(g - u i)) (fun y ↦ g y - f y) atTop := by
    rw [Metric.tendstoUniformly_iff] at ht ⊢
    refine fun ε hε ↦ (ht ε hε).mono fun i hi y ↦ ?_
    change dist (g y - f y) (g y - u i y) < ε
    rw [dist_sub_left]
    exact hi y
  obtain ⟨v,hv,hm⟩ := strict_max_limit x (fun i ↦ ⇑(g - u i)) (fun y ↦ g y - f y)
    (fun i ↦ (g - u i).contMDiff.continuous) (g.contMDiff.continuous.sub hf) ht' hx
  refine le_of_tendsto_of_tendsto
    (((continuous_relativeDet hp (p + ddC n X g)).tendsto x).comp hv) (hd x v hv) ?_
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source V x
  filter_upwards [hm, hv.eventually (e.val.open_source.mem_nhds he),hv.eventually hpos]
    with i hi hy hq
  change relativeDet hp (p + ddC n X g) (v i) ≤ relativeDet hp (p + ddC n X (u i)) (v i)
  rw [relativeDet_chart hp _ e hy, relativeDet_chart hp (p + ddC n X (u i)) e hy]
  apply div_le_div_of_nonneg_right _ (metricMatrix_det_pos hp e (e.val.map_source hy)).le
  exact (Complex.le_def.mp (det_le_det_of_posDef hq (compare_at_contact p g (u i) _ hi e hy))).1

end KAWA.Yau
