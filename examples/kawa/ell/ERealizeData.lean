module

public import YNormalize
public import MRealize
import all YNormalize

/-! # A smooth density with two reference volumes

The logarithmic path is based at the Kähler form b, whereas the requested
density is measured against p. One smooth function converts the two
equations for every candidate form and every scalar multiplier.
-/

public section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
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

variable {b : ↥(closedForms n X)}

/-- Rebase a prescribed smooth positive density at a different Kähler form.
This change of reference preserves the multiplier and needs no solution
of a Monge–Ampère equation. -/
theorem rebase_density (hp : IsKahler p) (hb : IsKahler b) (ρ : FunR)
    (hρ : ∀ x, 0 < ρ x) :
    ∃ F : FunR, (∀ x, Real.exp (F x) = ρ x / relativeDet hp b x) ∧
      ∀ (q : ↥(closedForms n X)) (k : ℝ),
        (∀ x, relativeDet hb q x = k * Real.exp (F x)) ↔
          ∀ x, relativeDet hp q x = k * ρ x := by
  let F := Yau.logFun ρ hρ - volumeLogRatio (kahlerVolume b hb) (kahlerVolume p hp)
  have hF (x : X) : Real.exp (F x) = ρ x / relativeDet hp b x := by
    change Real.exp (Real.log (ρ x) - volumeLogRatio _ _ x) = _
    rw [Yau.log_ratio, Real.exp_sub, Real.exp_log (hρ x), Real.exp_log (det_pos hp hb x)]
  refine ⟨F, hF, fun q k ↦ ?_⟩
  have he (x : X) : relativeDet hp b x * (k * Real.exp (F x)) = k * ρ x := by
    rw [hF, mul_left_comm, mul_comm (relativeDet hp b x), div_mul_cancel₀ _ (det_pos hp hb x).ne']
  constructor
  · intro h x
    rw [← Yau.density_trans hp hb, h, he]
  · intro h x
    apply mul_left_cancel₀ (det_pos hp hb x).ne'
    rw [Yau.density_trans hp hb, h, he]

end KAWA.Elliptic
