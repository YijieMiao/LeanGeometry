module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Smooth local corrections and smoothness of pointwise path limits -/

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

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    (σ κ : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, σ i ∈ Icc (0:ℝ) 1)
    (hk : ∀ i, 0 < κ i) (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r))
    {f : X → ℝ} (ht : ∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f ∧ f x₀ = 0 ∧
      ∃ b : ℝ, 0 < b ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi f j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
          (metricMatrix p j z).det.re) = r * F (j.val.symm z) - (-Real.log b) :=
  path_limit_smooth hp F x₀ σ κ u hs hk hu hq he hr ht

assert_no_sorry KAWA.Elliptic.path_limit_smooth
#print axioms KAWA.Elliptic.path_limit_smooth

end KAWA.Elliptic
