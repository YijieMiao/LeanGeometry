module

public import ECoercive
import Mathlib.Tactic.Linarith

/-! # The elliptic maximum argument for Calabi energy

The input differential inequality bounds the Laplacian of the energy from
below. Maximizing a linear combination of the energy and the trace then
gives a bound independent of the path parameter and multiplier.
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

private theorem maximum_algebra {S L T A D B : ℝ} (hA : 0 < A)
    (hL : -(A * (1 + S)) ≤ L) (hT : S ≤ D * T + B)
    (hmax : L + (A + 1) * D * T ≤ 0) :
    S ≤ A + (A + 1) * B := by
  have hs := mul_le_mul_of_nonneg_left hT (add_pos hA zero_lt_one).le
  linarith only [hL, hs, hmax]

/-- A uniform lower differential inequality for the Calabi energy implies
a uniform pointwise energy bound along the smooth elliptic path. -/
theorem calabi_max_bound [NeZero n] [ConnectedSpace X] (hp : IsKahler p)
    (F : FunR) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      (∀ x, -(A * (1 + calabiFunction hp hq x)) ≤
        complexLaplacian hq (calabiFunction hp hq) x) →
      ∀ x, calabiFunction hp hq x ≤ C := by
  obtain ⟨D, B, hD, hB, hco⟩ := path_trace_coercive hp F
  obtain ⟨N, hN, htr⟩ := path_equivalence hp F
  let d := (A + 1) * D
  have h1 := add_pos hA zero_lt_one
  have hd : 0 < d := mul_pos h1 hD
  refine ⟨A + (A + 1) * B + d * N, add_pos
    (add_pos_of_pos_of_nonneg hA (mul_nonneg h1.le hB)) (mul_pos hd hN), ?_⟩
  intro s hs k hk u q hq hu he hL x
  let H := calabiFunction hp hq + d • metricTrace hp q
  obtain ⟨y, _, hy⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty H.contMDiff.continuous.continuousOn
  have hmax := (complexLaplacian_maximum hq H (hy.isLocalMax univ_mem)).2
  unfold H at hmax
  rw [map_add, map_smul] at hmax
  change complexLaplacian hq (calabiFunction hp hq) y +
    d * complexLaplacian hq (metricTrace hp q) y ≤ 0 at hmax
  have hS := maximum_algebra hA (hL y) (hco s hs k hk u q hq hu he y) hmax
  have hT := (htr s hs k hk u q hq hu he).1 y
  calc
    _ ≤ H x := le_add_of_nonneg_right (mul_nonneg hd.le (metricTrace_nonneg hp hq x))
    _ ≤ H y := hy (mem_univ x)
    _ ≤ _ := add_le_add hS (mul_le_mul_of_nonneg_left hT.1 hd.le)

end KAWA.Elliptic
