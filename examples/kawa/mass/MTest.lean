module

public import LeanGeometry.Geometry.Kahler.MetricOrder
public import LeanGeometry.Geometry.Kahler.NefTrace
public import LeanGeometry.Geometry.Kahler.MetricTracePositive
public import LeanGeometry.Geometry.Kahler.TopPower
public import Mathlib.Analysis.Convex.Cone.Extension

/-! # Pairings with smooth scalar densities

Fix real Riemannian volume as reference. A contraction sends a closed
real (1,1)-form to its scalar pairing against a test field, relative to
that volume. The order is imposed at each point, including on forms
whose values are positive only there. We use the algebraic dual explicitly.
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

/-- Linear tests with smooth scalar outputs. Local positivity below forces
the value of a positive test to factor through evaluation at the point. -/
abbrev Test (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :=
  ↥(closedForms n X) →ₗ[ℝ] C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

@[expose] def atMatrix (a : ↥(closedForms n X)) (x : X) : Matrix (Fin n) (Fin n) ℂ :=
  metricMatrix a (achart V x) (chartAt V x x)

@[expose] def tests (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :
    PointedCone ℝ (Test n X) where
  carrier := {L | ∀ x a, (atMatrix a x).PosSemidef → 0 ≤ L a x}
  zero_mem' := fun _ _ _ ↦ le_rfl
  add_mem' := by
    intro L H hl hk x a ha
    exact add_nonneg (hl x a ha) (hk x a ha)
  smul_mem' := by
    rintro ⟨c,hc⟩ L hl x a ha
    exact mul_nonneg hc (hl x a ha)

omit [IsManifold 𝓘(ℂ,V) ω X] [T2Space X] [CompactSpace X] in
theorem test_mono {L : Test n X} (hl : L ∈ tests n X) (x : X)
    {a b : ↥(closedForms n X)} (h : atMatrix a x ≤ atMatrix b x) :
    L a x ≤ L b x := by
  have hh : (atMatrix (b + (-1 : ℝ) • a) x).PosSemidef := by
    rw [atMatrix, metricMatrix_add,metricMatrix_smul,neg_one_smul, ← sub_eq_add_neg,
      ← nonneg_iff_posSemidef,sub_nonneg]
    exact h
  have hh' := hl x _ hh
  rw [map_add,map_smul,neg_one_smul] at hh'
  change 0 ≤ L b x + -L a x at hh'
  exact sub_nonneg.mp (by rwa [sub_eq_add_neg])

theorem trace_test (hp : IsKahler p) : metricTrace hp ∈ tests n X := by
  intro x a ha
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  obtain ⟨R,hR,he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    (metricMatrix_posDef hp e hz).inv.isStrictlyPositive
  change (metricMatrix a e (e.val x)).PosSemidef at ha
  have hn := (hR.posSemidef_star_left_conjugate_iff.mpr ha).trace_nonneg
  have ht := metricTrace_apply hp a e hz
  rw [e.val.left_inv hx] at ht
  rw [trace_mul_cycle (star R), ← he, ← ht] at hn
  exact (Complex.nonneg_iff.mp hn).1

theorem test_nonneg {L : Test n X} (hl : L ∈ tests n X) (hp : IsKahler p) (x : X) :
    0 ≤ L p x :=
  hl x p (metricMatrix_posDef hp (achart V x) ((chartAt V x).map_source
    (mem_chart_source V x))).posSemidef

/-- The pointwise inequality behind Tosatti, Lemma 2.2. -/
theorem trace_control {L : Test n X} (hl : L ∈ tests n X)
    (hp : IsKahler p) (hq : IsKahler q) (x : X) :
    L p x ≤ metricTrace hq p x * L q x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := matrix_le_trace_mul (metricMatrix_posDef hq e hz)
    (metricMatrix_posDef hp e hz).posSemidef
  rw [← metricTrace_apply hq p e hz,e.val.left_inv hx] at h
  have hle : atMatrix p x ≤ atMatrix (metricTrace hq p x • q) x := by
    rw [atMatrix,atMatrix,metricMatrix_smul]
    rw [Complex.coe_smul] at h
    exact h
  have ho := test_mono hl x hle
  rw [map_smul] at ho
  exact ho

/-- Pairing with one closed form, normalized by real metric volume. -/
@[expose] def pair (hp : IsKahler p) (L : Test n X) : ↥(closedForms n X) →ₗ[ℝ] ℝ where
  toFun a := ∫ x, L a x ∂μ(hp)
  map_add' a b := by
    rw [map_add]
    exact integral_add (integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
      (L a).contMDiff.continuous) (integrable_of_continuous_riemannianVolumeMeasure
        (realMetric hp) (L b).contMDiff.continuous)
  map_smul' c a := by
    rw [map_smul]
    exact integral_const_mul c (fun x ↦ L a x)

@[expose] def evalForm (hp : IsKahler p) (a : ↥(closedForms n X)) :
    Test n X →ₗ[ℝ] ℝ where
  toFun L := pair hp L a
  map_add' L H := integral_add (integrable_of_continuous_riemannianVolumeMeasure (realMetric hp)
    (L a).contMDiff.continuous) (integrable_of_continuous_riemannianVolumeMeasure
      (realMetric hp) (H a).contMDiff.continuous)
  map_smul' c L := integral_const_mul c (fun x ↦ L a x)

/-- Transposed ddC in the integrated pairing. -/
@[expose] def transpose (hp : IsKahler p) :
    Test n X →ₗ[ℝ] (FunR →ₗ[ℝ] ℝ) where
  toFun L := (pair hp L).comp (ddC n X)
  map_add' L H := LinearMap.ext fun φ ↦ (evalForm hp (ddC n X φ)).map_add L H
  map_smul' c L := LinearMap.ext fun φ ↦ (evalForm hp (ddC n X φ)).map_smul c L

theorem transpose_trace (hp : IsKahler p) : transpose hp (metricTrace hp) = 0 :=
  LinearMap.ext fun φ ↦ integral_metricTrace_exact hp (isExactForm_ddC φ)

theorem pair_class (hp : IsKahler p) {L : Test n X} (hl : transpose hp L = 0)
    (he : classOf n X q = classOf n X α) : pair hp L q = pair hp L α := by
  obtain ⟨u,rfl⟩ := (class_eq_iff n X q α).mp he
  rw [map_add,show pair hp L (ddC n X u) = 0 from LinearMap.congr_fun hl u,add_zero]

end KAWA.Mass
