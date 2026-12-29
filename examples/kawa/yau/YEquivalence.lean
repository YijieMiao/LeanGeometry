module

public import YOsc
public import LeanGeometry.Geometry.Kahler.MetricOrder

/-! # Two-sided control of the metric from an oscillation bound -/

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

/-- Reversing the volume quotient changes the sign of the logarithm. -/
theorem reverse_log (hp : IsKahler p) (hq : IsKahler q) (x : X) :
    volumeLogRatio (kahlerVolume p hp) (kahlerVolume q hq) x =
      -Real.log (relativeDet hp q x) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  rw [log_ratio, relativeDet_chart hq p e hx, relativeDet_chart hp q e hx,
    ← Real.log_inv, inv_div]

private theorem upper (hp : IsKahler p) (hq : IsKahler q) {C : ℝ}
    (ht : ∀ x, metricTrace hp q x ≤ C)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (v : V) :
    q.val e z ![v,Complex.I • v] ≤ C * p.val e z ![v,Complex.I • v] := by
  apply (metric_le_trace_mul hp hq e hz v).trans
  apply mul_le_mul_of_nonneg_right (ht _)
  by_cases hv : v = 0
  · rw [hv,metricMatrix_eval p e hz]
    simp
  exact (hp e z hz v hv).le

/-- Both constants are chosen before the solution and the path parameter. -/
theorem equivalent_of_osc [NeZero n] [Nonempty X] (hp : IsKahler p) (F : FunR) (O : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        ∀ hq : IsKahler q, q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        (∀ x y, u x - u y ≤ O) →
        (∀ x, metricTrace hp q x ≤ C ∧ metricTrace hq p x ≤ C) ∧
        ∀ (e : Chart n X) (z : V), z ∈ e.val.target → ∀ v : V,
          q.val e z ![v,Complex.I • v] ≤ C * p.val e z ![v,Complex.I • v] ∧
          p.val e z ![v,Complex.I • v] ≤ C * q.val e z ![v,Complex.I • v] := by
  obtain ⟨A,B,hA,hB,ht⟩ := path_trace hp F
  obtain ⟨R,_,hR⟩ := bounded_smooth F
  let U := B * Real.exp (A * O)
  let W := U ^ (n-1) / ((n-1).factorial : ℝ) * Real.exp (2*R)
  refine ⟨max U W,lt_of_lt_of_le (mul_pos hB (Real.exp_pos _)) (le_max_left U W),?_⟩
  intro s hs k hk u q hq hu he ho
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty u.contMDiff.continuous.continuousOn
  have ht' (x : X) : metricTrace hp q x ≤ U :=
    (ht s hs k hk u q hq hu he (u y) (fun z ↦ hy (mem_univ z)) x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ho x y) hA.le)) hB.le)
  have hu' (x : X) := (ht' x).trans (le_max_left U W)
  have hw (x : X) : metricTrace hq p x ≤ max U W := by
    have h := metricTrace_le_exp_log_ratio (NeZero.pos n) hq hp x
    rw [reverse_log] at h
    have hlog := ((path_log_bound hp F hR u hq hu hs hk he).2 x)
    refine h.trans (le_trans ?_ (le_max_right U W))
    exact mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (metricTrace_nonneg hp hq x) (ht' x) _) (factorial_pos_real _).le)
      (Real.exp_le_exp.mpr ((neg_le_abs _).trans hlog)) (Real.exp_pos _).le
      (div_nonneg (pow_nonneg ((metricTrace_nonneg hp hq x).trans (ht' x)) _) (factorial_pos_real _).le)
  exact ⟨fun x ↦ ⟨hu' x, hw x⟩,fun e z hz v ↦
    ⟨upper hp hq hu' e z hz v, upper hq hp hw e z hz v⟩⟩

end KAWA.Yau
