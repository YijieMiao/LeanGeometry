module

public import MChart
public import MByParts
public import MAction
public import CTRegularCurrent

/-! # Distributional exterior derivative of the global action -/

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
open LocalRegularization

/-- The open coordinate target used for test functions. -/
abbrev domain (e : Chart n X) : TopologicalSpace.Opens V := ⟨e.val.target, e.val.open_target⟩

/-- The alternating triple of derivatives of a compactly supported test.
It takes values in the same global test space as the original probes. -/
@[expose] def boundary (hp : IsKahler p) (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v : Fin 3 → V) : Test n X :=
  ∑ i : Fin 3, (-1 : ℝ) ^ i.val •
    probePair (achart V a) (i.removeNth v 0) (i.removeNth v 1)
      (normalize hp (achart V a) (TestFunction.lineDerivCLM ℝ (v i) φ))

theorem pair_boundary (hp : IsKahler p) (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v : Fin 3 → V)
    (b : ↥(closedForms n X)) : pair hp (boundary hp a φ v) b = 0 := by
  change evalForm hp b (boundary hp a φ v) = 0
  rw [boundary, map_sum]
  have h := closed_test_zero (coordHaar n) (b.val (achart V a))
    (fun z hz ↦ ⟨(b.property.2.1 (achart V a) z hz).1, (b.property.2.1 (achart V a) z hz).2.1⟩) φ v
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  change pair hp (probePair (achart V a) _ _ _) b = _
  rw [pair_probePair]
  simp only [← tuple_eq (i.removeNth v)]

theorem action_boundary (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : X) (φ : 𝓓(domain (achart V a), ℝ)) (v : Fin 3 → V) :
    action hp α u (boundary hp a φ v) = 0 := by
  have hz : transpose hp (boundary hp a φ v) = 0 :=
    LinearMap.ext fun g ↦ pair_boundary hp a φ v (ddC n X g)
  rw [action_of_transpose_eq_zero hp α u hz, pair_boundary]

end KAWA.Mass
