module

public import YSolveApprox
public import YCurrent

/-! # Convergence of the global approximations in every mixed component -/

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

open scoped Distributions

/-- Distributional convergence of scalar potentials gives convergence of all
coordinate components of the closed forms. The forms are globally defined. -/
theorem mixed_convergence (hp : IsKahler p) (α : ↥(closedForms n X))
    (u : X → ℝ) (v : ℝ → FunR)
    (hw : ∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * v s x ∂μ(hp)) (𝓝[>] 0)
      (𝓝 (∫ x, g x * u x ∂μ(hp))))
    (x : X) (φ : 𝓓(domain (achart V x), ℝ)) (a b : V) :
    Tendsto (fun s ↦ ∫ z, φ z * (α + ddC n X (v s)).val (achart V x) z ![a,b] ∂coordHaar n)
      (𝓝[>] 0) (𝓝 ((∫ z, φ z * α.val (achart V x) z ![a,b] ∂coordHaar n) +
        ∫ y, pushTest hp (achart V x) (leviTest φ a b) y * u y ∂μ(hp))) := by
  let e := achart V x
  let F := fun (q : ↥(closedForms n X)) z ↦ q.val e z ![a,b]
  have hi (q : ↥(closedForms n X)) := integrable_test_mul (coordHaar n) φ (F q) (fun z hz ↦
    (ContinuousAlternatingMap.apply ℝ V ℝ ![a,b]).continuous.continuousAt.comp
      (q.property.2.1 e z hz).1.continuousAt)
  apply ((hw (pushTest hp e (leviTest φ a b))).const_add _).congr'
  refine Eventually.of_forall fun s ↦ ?_
  dsimp only [e]
  rw [smooth_levi_integral hp x φ a b (v s)]
  change (∫ z, φ z * F α z ∂coordHaar n) + (∫ z, φ z * F (ddC n X (v s)) z ∂coordHaar n) =
    ∫ z, φ z * (F α z + F (ddC n X (v s)) z) ∂coordHaar n
  simp_rw [mul_add]
  exact (integral_add (hi α) (hi _)).symm

end KAWA.Yau
