module

public import YUnit
public import YBot
public import YHeat
public import YDensity

/-! # Weak Poisson solvability for finite positive measures -/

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

open DifferentialGeometry.Analysis.Heat.Kernel
attribute [local instance] realEuclideanModel_finrank_ne_zero

/-- Heat evolution up to unit time plus a smooth correction. The value at
a pole is left at minus infinity. All tests use the same representative. -/
theorem weak_poisson_ereal [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) :
    ∃ ψ : X → EReal, UpperSemicontinuous ψ ∧ (∀ x, ψ x ≠ ⊤) ∧
      (∀ᵐ x ∂μ(hp), ψ x ≠ ⊥) ∧ Integrable (fun x ↦ (ψ x).toReal) μ(hp) ∧
      ∀ g : FunR, (∫ x, metricTrace hp (ddC n X g) x * (ψ x).toReal ∂μ(hp)) =
        (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) := by
  obtain ⟨ρ,_,hρ⟩ := heat_density hp ν
  exact integrated_balance hp ν a hm (heatKernel (realMetric hp))
    (continuousOn_heatKernel _) (fun _ h ↦ heatKernel_nonneg _ h)
    (fun _ h ↦ integral_heatKernel _ h) ρ hρ (heat_pairing hp)

/-- The complex Laplacian acts on the test function. The sign convention
is Δu = ν − a μ. No regularity or absolute continuity of ν is required. -/
theorem weak_poisson [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (ν : @Measure X (borel X)) [IsFiniteMeasure ν] (a : FunR)
    (hm : ν.real univ = ∫ x, a x ∂μ(hp)) :
    ∃ (u : X → ℝ) (ψ : X → WithBot ℝ), Integrable u μ(hp) ∧ UpperSemicontinuous ψ ∧
      (∀ᵐ x ∂μ(hp), ψ x = ↑(u x)) ∧ ∀ g : FunR,
        (∫ x, u x * complexLaplacian hp g x ∂μ(hp)) =
          (∫ x, g x ∂ν) - ∫ x, g x * a x ∂μ(hp) := by
  obtain ⟨φ,hφ,ht,hf,hi,hg⟩ := weak_poisson_ereal hp ν a hm
  obtain ⟨ψ,hψ,hb,he⟩ := to_withBot hφ ht
  refine ⟨fun x ↦ (φ x).toReal, ψ,hi,hψ,?_,?_⟩
  · filter_upwards [hf] with x hx
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp (mt (hb x).mp hx)
    rw [← he, ← hr, WithBot.unbotD_coe]
  · intro g
    rw [complexLaplacian_eq_trace, ← hg g]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

end KAWA.Yau
