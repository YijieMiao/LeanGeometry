module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # The maximum estimate and its interpretation in any chart -/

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

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (F : FunR) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      (∀ x, -(A * (1 + calabiFunction hp hq x)) ≤
        complexLaplacian hq (calabiFunction hp hq) x) →
      ∀ x, calabiFunction hp hq x ≤ C :=
  calabi_max_bound hp F hA

example (hp : IsKahler p) (F : FunR) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      (∀ x, -(A * (1 + calabiFunction hp hq x)) ≤
        complexLaplacian hq (calabiFunction hp hq) x) →
      ∀ e : Chart n X, ∀ z ∈ e.val.target, calabiEnergy p q e z ≤ C := by
  obtain ⟨C, hC, H⟩ := calabi_max_bound hp F hA
  refine ⟨C, hC, ?_⟩
  intro s hs k hk u q hq hu he hL e z hz
  rw [← calabiFunction_apply hp hq e hz]
  exact H s hs k hk u q hq hu he hL _

assert_no_sorry KAWA.Elliptic.calabi_max_bound
#print axioms KAWA.Elliptic.calabi_max_bound

end KAWA.Elliptic
