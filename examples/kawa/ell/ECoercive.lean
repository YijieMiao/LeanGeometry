module

public import YCZero
public import YPath
public import LeanGeometry.KahlerRicciFlow.CalabiControl
public import LeanGeometry.KahlerRicciFlow.CalabiInvariant
import Mathlib.Tactic.Linarith

/-! # Trace coercivity on the elliptic Calabi path

In the spatial trace identity of KAWA (3.23), the Ricci term is controlled
by the prescribed logarithmic density. The two trace bounds proved along
the path control the curvature error, and the mixed contraction controls
the full Calabi energy. No uniform derivative estimate is assumed.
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

private theorem trace_algebra {S L T r P C R N : ℝ} (hC : 0 ≤ C)
    (hs : S ≤ C * T) (hr : r ≤ R) (hp : P ≤ N) (hl : T - r - P ≤ L) :
    S ≤ C * L + C * (R + N) := by
  rw [← mul_add]
  exact hs.trans (mul_le_mul_of_nonneg_left (by linarith only [hl, hr, hp]) hC)

private theorem ricci_upper (hp : IsKahler p) (F : FunR) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, metricTrace hp (ricciForm q hq) x ≤ R := by
  obtain ⟨R, hR, hr⟩ := bounded_smooth (metricTrace hp (ricciForm p hp))
  obtain ⟨D, hD, hd⟩ := bounded_smooth (metricTrace hp (ddC n X F))
  refine ⟨R + D, add_nonneg hR hD, ?_⟩
  intro s hs k hk q hq he x
  rw [ricci_path hp hq F hk he, map_sub, map_smul]
  change metricTrace hp (ricciForm p hp) x - s * metricTrace hp (ddC n X F) x ≤ R + D
  have hb : |s * metricTrace hp (ddC n X F) x| ≤ D := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hd x)
  rw [sub_eq_add_neg]
  exact add_le_add (abs_le.mp (hr x)).2 (neg_le.mp (abs_le.mp hb).1)

/-- The trace Laplacian controls the Calabi energy uniformly over every
smooth positive solution on the path. Both constants are chosen before
the parameter, multiplier, potential, metric and evaluation point. -/
theorem path_trace_coercive [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (F : FunR) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, calabiFunction hp hq x ≤ A * complexLaplacian hq (metricTrace hp q) x + B := by
  obtain ⟨C, hC, ht⟩ := path_equivalence hp F
  obtain ⟨R, hR, hr⟩ := ricci_upper hp F
  obtain ⟨K, hK, hl⟩ := trace_laplacian_lower hp
  refine ⟨C, C * (R + K * C * C), hC, mul_nonneg hC.le
    (add_nonneg hR (mul_nonneg (mul_nonneg hK hC.le) hC.le)), ?_⟩
  intro s hs k hk u q hq hu he x
  obtain ⟨e, z, hz, rfl, hL⟩ := hl x
  obtain ⟨hforward, hreverse⟩ := (ht s hs k hk u q hq hu he).1 (e.val.symm z)
  have hcurv := mul_le_mul (mul_le_mul_of_nonneg_left hforward hK) hreverse
    (metricTrace_nonneg hq hp _) (mul_nonneg hK hC.le)
  have hsquare := (Complex.nonneg_iff.mp
    (traceTensorSquare_nonneg (metricMatrix_posDef hp e hz) (metricMatrix_posDef hq e hz)
      (relativeMetricDerivative p q e z))).1
  have hS := (calabiEnergy_le_trace hp hq e hz).trans
    (mul_le_mul_of_nonneg_right hreverse hsquare)
  rw [calabiFunction_apply hp hq e hz]
  exact trace_algebra hC.le hS (hr s hs k hk q hq he _) hcurv (hL q hq)

end KAWA.Elliptic
