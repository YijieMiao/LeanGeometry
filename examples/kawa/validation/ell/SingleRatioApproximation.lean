module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Public uses of the smooth volume equation and the strict ratio -/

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

open scoped Distributions
variable [NeZero n] [ConnectedSpace X]

variable (hp : IsKahler p) (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
include ha hv

example :
    let m := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let c := topPowerIntegral hp α / ((n : ℝ) * m)
    0 < m ∧ 0 < c ∧ ∃ ψ : X → WithBot ℝ, RepresentsCurrent hp α c ψ ∧
      ∃ (u : ℝ → FunR)
        (R : ∀ a : X, LocalRegularization.PositiveCurrent (domain (achart V a)) (imag n)),
        (∀ s > 0, classOf n X (α + ddC n X (u s)) = classOf n X α) ∧
        (∀ s > 0, ∀ x, (n : ℝ) * c ≤ metricTrace hp (α + ddC n X (u s)) x) ∧
        (∀ s > 0, (∫ x, u s x ∂μ(hp)) = ∫ x, (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ g : FunR, Tendsto (fun s ↦ ∫ x, g x * u s x ∂μ(hp)) (𝓝[>] 0)
          (𝓝 (∫ x, g x * (ψ x).unbotD 0 ∂μ(hp)))) ∧
        (∀ a, (R a).IsClosed) ∧
        (∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)) (v w : V),
          (R a).act η ![v,w] = (∫ z, η z * α.val (achart V a) z ![v,w] ∂coordHaar n) +
            ∫ x, pushTest hp (achart V a) (leviTest η v w) x * (ψ x).unbotD 0 ∂μ(hp)) ∧
        (∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)), (∀ z, 0 ≤ η z) → ∀ v : V,
          c * (∫ z, η z * p.val (achart V a) z ![v, Complex.I • v] ∂coordHaar n) ≤
            (R a).act η ![v, Complex.I • v]) ∧
        ∀ (a : X) (η : 𝓓(domain (achart V a), ℝ)) (v w : V),
          Tendsto (fun s ↦ ∫ z, η z * (α + ddC n X (u s)).val (achart V a) z ![v,w] ∂coordHaar n)
            (𝓝[>] 0) (𝓝 ((R a).act η ![v,w])) :=
  KAWA.Elliptic.ratio_approximation hp ha hv

assert_no_sorry KAWA.Elliptic.ratio_approximation
#print axioms KAWA.Elliptic.ratio_approximation

end KAWA.Elliptic
