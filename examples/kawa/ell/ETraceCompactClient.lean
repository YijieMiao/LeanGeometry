module

import ETraceCompact
import Mathlib.Util.AssertNoSorry

/-! # Subsequence and uniform first order control of the trace -/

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

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR)
    (s k : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hk : ∀ i, 0 < k i) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    (∃ (f : X → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun i x ↦ metricTrace hp (ddC n X (u (φ i))) x) f atTop) ∧
    ∀ (e : Chart n X) (K : Set V), IsCompact K → K ⊆ e.val.target →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ K,
        ‖fderiv ℝ (metricTrace hp (ddC n X (u i)) ∘ e.val.symm) z‖ ≤ C :=
  path_trace_subsequence hp F s k u hs hk hq he

-- The limit is continuous, and the same subsequence retains the derivative
-- bound on every compact subchart.
example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR)
    (s k : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hk : ∀ i, 0 < k i) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = k i * Real.exp (s i * F x)) :
    ∃ (f : X → ℝ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧
      TendstoUniformly (fun i x ↦ metricTrace hp (ddC n X (u (φ i))) x) f atTop ∧
      ∀ (e : Chart n X) (K : Set V), IsCompact K → K ⊆ e.val.target →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ K,
          ‖fderiv ℝ (metricTrace hp (ddC n X (u (φ i))) ∘ e.val.symm) z‖ ≤ C := by
  obtain ⟨⟨f, φ, hφ, ht⟩, hb⟩ := path_trace_subsequence hp F s k u hs hk hq he
  have hf := ht.continuous (Eventually.of_forall fun i ↦
    (metricTrace hp (ddC n X (u (φ i)))).contMDiff.continuous).frequently
  refine ⟨f, φ, hf, hφ, ht, ?_⟩
  intro e K hK hsub
  obtain ⟨C, hC, hc⟩ := hb e K hK hsub
  exact ⟨C, hC, fun i ↦ hc (φ i)⟩

assert_no_sorry KAWA.Elliptic.path_trace_subsequence
#print axioms KAWA.Elliptic.path_trace_subsequence

end KAWA.Elliptic
