module

public import MTest
public import MDual

/-! # Trace domination and simultaneous extension for all positive tests

The abstract order-extension lemma requires a majorant. Here it is
proved for each positive test, using compactness and the trace inequality.
The scalar correction lives in the algebraic bidual of smooth functions.
-/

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

theorem trace_domination (hp : IsKahler p) {L : Test n X}
    (hl : L ∈ tests n X) (x : X) (a : ↥(closedForms n X)) (ha : (atMatrix a x).PosSemidef) :
    L a x ≤ metricTrace hp a x * L p x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  change (metricMatrix a e (e.val x)).PosSemidef at ha
  have h := matrix_le_trace_mul (metricMatrix_posDef hp e hz) ha
  rw [← metricTrace_apply hp a e hz,e.val.left_inv hx,Complex.coe_smul] at h
  have hle : atMatrix a x ≤ atMatrix (metricTrace hp a x • p) x := by
    rw [atMatrix,atMatrix,metricMatrix_smul]
    exact h
  have ho := test_mono hl x hle
  rw [map_smul] at ho
  exact ho

theorem trace_majorant (hp : IsKahler p) {L : Test n X}
    (hl : L ∈ tests n X) {c : ℝ} (hc : ∀ x, L p x ≤ c) :
    c • metricTrace hp - L ∈ tests n X := by
  intro x a ha
  change 0 ≤ c * metricTrace hp a x - L a x
  apply sub_nonneg.mpr
  rw [mul_comm]
  exact (trace_domination hp hl x a ha).trans
    (mul_le_mul_of_nonneg_left (hc x) (trace_test hp x a ha))

/-- This order bound holds with the actual mass of the trace test. -/
theorem mass_bound (hp : IsKahler p) (T : Test n X →ₗ[ℝ] ℝ)
    (ht : ∀ L ∈ tests n X, 0 ≤ T L)
    {L : Test n X} (hl : L ∈ tests n X) {c : ℝ} (hc : ∀ x, L p x ≤ c) :
    T L ≤ c * T (metricTrace hp) := by
  have h := ht _ (trace_majorant hp hl hc)
  rw [map_sub,map_smul,sub_nonneg] at h
  exact h

/-- The same witness acts on all tests. No continuity of this bidual
element is implicit in the equivalence. -/
theorem lamari_pairing_iff (hp : IsKahler p) (α : ↥(closedForms n X)) (δ : ℝ) :
    (∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
      δ * pair hp L p ≤ pair hp L α + u (transpose hp L)) ↔
    ∀ L ∈ tests n X, transpose hp L = 0 → δ * pair hp L p ≤ pair hp L α := by
  constructor
  · rintro ⟨u,hu⟩ L hl he
    simpa only [he,map_zero,add_zero] using hu L hl
  intro h
  let A := evalForm hp α - δ • evalForm hp p
  have hA : ∀ L ∈ tests n X, transpose hp L = 0 → 0 ≤ A L :=
    fun L hl he ↦ sub_nonneg.mpr (h L hl he)
  obtain ⟨u,hu⟩ := exists_bounded_transpose (tests n X) (transpose hp) A
    (metricTrace hp) (transpose_trace hp) (trace_test hp) hA
  refine ⟨u,fun L hl ↦ ?_⟩
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (L p).contMDiff.continuous.continuousOn
  have hle (x : X) : L p x ≤ c := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using hc x (mem_univ x))
  have hu' := hu L hl ⟨c,trace_majorant hp hl hle⟩
  change 0 ≤ pair hp L α - δ * pair hp L p + u (transpose hp L) at hu'
  rwa [sub_add_eq_add_sub,sub_nonneg] at hu'

/-- Every nef class has a single positive weak representative on the
entire test cone. Strict positivity needs a separate estimate. -/
theorem nef_pairing (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) :
    ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
      0 ≤ pair hp L α + u (transpose hp L) := by
  suffices h : ∀ L ∈ tests n X, transpose hp L = 0 → 0 * pair hp L p ≤ pair hp L α by
    simpa only [zero_mul] using (lamari_pairing_iff hp α 0).mpr h
  intro L hl he
  rw [zero_mul]
  have hs : Ioi (0 : ℝ) ⊆ {t | 0 ≤ pair hp L α + t * pair hp L p} := by
    intro t ht
    have hm : classOf n X (α + t • p) ∈ kahlerCone n X := by
      rw [map_add]
      exact nef_add_kahler n X _ _ ha ⟨_,hp.smul ht,rfl⟩
    obtain ⟨a,hk,hc⟩ := hm
    have ha' : 0 ≤ pair hp L a := integral_nonneg (test_nonneg hl hk)
    rw [pair_class hp he hc,map_add,map_smul,smul_eq_mul] at ha'
    exact ha'
  have h := closure_minimal hs (isClosed_le continuous_const
    (continuous_const.add (continuous_id.mul continuous_const)))
  rw [closure_Ioi] at h
  have hh : 0 ≤ pair hp L α + 0 * pair hp L p := h (Set.mem_Ici.mpr le_rfl)
  simpa only [zero_mul,add_zero] using hh

end KAWA.Mass
