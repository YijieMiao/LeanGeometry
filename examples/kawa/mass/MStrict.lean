module

public import MComparison
public import LeanGeometry.Geometry.Kahler.NefAndBig

/-! # A uniform strict estimate from the smooth prescribed volume problem

A nonnegative test may vanish on a large set. Perturbation by the reference
trace produces a strictly positive density, without changing the annihilation
of exact forms. The polynomial shift is chosen before either the test or
the perturbation parameter. This file does not prove Yau's theorem.
-/

public section
noncomputable section
namespace KAWA.Mass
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

theorem remove_trace_perturbation (hp : IsKahler p) [NeZero n]
    (α : ↥(closedForms n X)) (t : ℝ)
    (h : ∀ L ∈ tests n X, transpose hp L = 0 → (∀ x, 0 < L p x) →
      t * pair hp L p ≤ pair hp L α) :
    ∀ L ∈ tests n X, transpose hp L = 0 → t * pair hp L p ≤ pair hp L α := by
  intro L hl hz
  let A := evalForm hp α - t • evalForm hp p
  let B := metricTrace hp
  have hs : Ioi (0 : ℝ) ⊆ {s | 0 ≤ A L + s * A B} := by
    intro s hs
    have htest : L + s • B ∈ tests n X :=
      (tests n X).add_mem hl ((tests n X).smul_mem (le_of_lt hs) (trace_test hp))
    have hzero : transpose hp (L + s • B) = 0 := by
      rw [map_add,map_smul,hz,transpose_trace hp,smul_zero,add_zero]
    have hpos (x : X) : 0 < (L + s • B) p x :=
      add_pos_of_nonneg_of_pos (test_nonneg hl hp x) (mul_pos hs (metricTrace_pos hp hp x))
    have hnon : 0 ≤ A (L + s • B) := sub_nonneg.mpr (h _ htest hzero hpos)
    rw [map_add,map_smul,smul_eq_mul] at hnon
    exact hnon
  have hc : IsClosed {s : ℝ | 0 ≤ A L + s * A B} :=
    isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hh := closure_minimal hs hc
  rw [closure_Ioi] at hh
  have h0 : 0 ≤ A L + 0 * A B := hh (Set.mem_Ici.mpr le_rfl)
  rw [zero_mul,add_zero] at h0
  exact sub_nonneg.mp h0

/-- A quantitative dual estimate. The independent input is smooth
prescribed-volume solvability for Kähler classes. No singular metric,
regularization, lower bound for the answer, or test-dependent constant
is provided by this input. -/
theorem uniform_dual_estimate [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    ∃ t : ℝ, 0 < t ∧ ∀ L ∈ tests n X, transpose hp L = 0 →
      t * pair hp L p ≤ pair hp L α := by
  obtain ⟨t,ht,hs⟩ := exists_small_shift hp hv
  have hm : classOf n X (α + t • p) ∈ kahlerCone n X := by
    rw [map_add]
    exact nef_add_kahler n X _ _ ha ⟨_,hp.smul ht,rfl⟩
  obtain ⟨b,hb,hbc⟩ := hm
  refine ⟨t,ht,remove_trace_perturbation hp α t ?_⟩
  intro L hl hz hpos
  obtain ⟨q,k,hq,hc,hk,he⟩ := hy b hb (L p) hpos
  exact positive_density_bound hp hs hl hz hq (hc.trans hbc) hk he

theorem strict_pairing [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    ∃ t : ℝ, 0 < t ∧ ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
      t * pair hp L p ≤ pair hp L α + u (transpose hp L) := by
  obtain ⟨t,ht,h⟩ := uniform_dual_estimate hp ha hv hy
  exact ⟨t,ht,(lamari_pairing_iff hp α t).mpr h⟩

end KAWA.Mass
