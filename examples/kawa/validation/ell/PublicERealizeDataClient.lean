module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Changing the reference volume while preserving the prescribed density -/

section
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

example (hp : IsKahler p) (hb : IsKahler b) (ρ : FunR) (hρ : ∀ x, 0 < ρ x) :
    ∃ F : FunR, (∀ x, Real.exp (F x) = ρ x / relativeDet hp b x) ∧
      ∀ (q : ↥(closedForms n X)) (k : ℝ),
        (∀ x, relativeDet hb q x = k * Real.exp (F x)) ↔
          ∀ x, relativeDet hp q x = k * ρ x :=
  rebase_density hp hb ρ hρ

-- A unit endpoint equation in the moving reference gives exactly the
-- prescribed fixed-reference equation, with no change of multiplier.
example (hp : IsKahler p) (hb : IsKahler b) (ρ : FunR) (hρ : ∀ x, 0 < ρ x) :
    ∃ F : FunR, ∀ (k : ℝ) (u : FunR),
      (∀ x, relativeDet hb (b + ddC n X u) x = k * Real.exp (1 * F x)) →
        ∀ x, relativeDet hp (b + ddC n X u) x = k * ρ x := by
  obtain ⟨F, _, h⟩ := rebase_density hp hb ρ hρ
  refine ⟨F, fun k u he ↦ (h _ k).mp ?_⟩
  simpa only [one_mul] using he

assert_no_sorry KAWA.Elliptic.rebase_density
#print axioms KAWA.Elliptic.rebase_density

end KAWA.Elliptic
