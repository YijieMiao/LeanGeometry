module

public import YUnique
public import LeanGeometry.KahlerRicciFlow.TraceEvolution
public import LeanGeometry.Geometry.Kahler.MetricTraceDet
public import Mathlib.Tactic.Ring

/-! # The elliptic logarithmic trace inequality and the maximum point of Yau auxiliary function -/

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

/-- Invariant log of the volume ratio, using the convention of Tosatti (1.1). -/
theorem log_ratio (hp : IsKahler p) (hq : IsKahler q) (x : X) :
    volumeLogRatio (kahlerVolume q hq) (kahlerVolume p hp) x = Real.log (relativeDet hp q x) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := kahlerVolume_log_ratio hq hp e (e.val.map_source hx)
  rw [e.val.left_inv hx] at h
  exact h

private theorem cancel_square {S Q R F E L C : ℝ} (hS : 0 < S)
    (hL : E - R - C * S * Q ≤ L) (hg : F / S ≤ E) :
    -R / S - (L / S - F / S^2) ≤ C * Q := by
  calc
    _ = (-R - L + F / S) / S := by ring
    _ ≤ _ := (div_le_iff₀ hS).mpr (by linarith only [hL,hg])

/-- The background constant is chosen before the comparison metric. -/
theorem elliptic_log_trace [NeZero n] (hp : IsKahler p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ↥(closedForms n X)) (hq : IsKahler q) (x : X),
      -metricTrace hp (ricciForm q hq) x / metricTrace hp q x -
        complexLaplacian hq (logMetricTrace hp hq) x ≤ C * metricTrace hq p x := by
  obtain ⟨C,hC,H⟩ := trace_laplacian_lower hp
  refine ⟨C,hC,?_⟩
  intro q hq x
  obtain ⟨e,z,hz,rfl,h⟩ := H x
  rw [relative_log_trace_laplacian]
  exact cancel_square (metricTrace_pos hp hq _) (h _ hq)
    (relative_trace_gradient_le hp hq e hz)

/-- At a local maximum the reciprocal trace is controlled by the scalar
trace of Ricci whenever the direct trace exceeds one. -/
theorem reverse_at_max [NeZero n] (hp : IsKahler p) (hq : IsKahler q)
    (u : FunR) (he : q = p + ddC n X u) (x : X) {C R : ℝ}
    (hl : -metricTrace hp (ricciForm q hq) x / metricTrace hp q x -
        complexLaplacian hq (logMetricTrace hp hq) x ≤ C * metricTrace hq p x)
    (hr : metricTrace hp (ricciForm q hq) x ≤ R) (hR : 0 ≤ R)
    (hx : IsLocalMax (⇑(logMetricTrace hp hq - (C+1) • u)) x) (hs : 1 ≤ metricTrace hp q x) :
    metricTrace hq p x ≤ (C+1) * (n:ℝ) + R := by
  have hu : complexLaplacian hq u x = (n:ℝ) - metricTrace hq p x := by
    have hh : ddC n X u = q - p := by rw [he, add_sub_cancel_left]
    rw [complexLaplacian_eq_trace, hh, map_sub]
    exact congrArg (· - metricTrace hq p x) (metricTrace_self hq x)
  have h := (complexLaplacian_maximum hq _ hx).2
  rw [map_sub, map_smul] at h
  change complexLaplacian hq (logMetricTrace hp hq) x -
    (C+1) * complexLaplacian hq u x ≤ 0 at h
  rw [hu] at h
  have hr' : -R ≤ -metricTrace hp (ricciForm q hq) x / metricTrace hp q x := by
    apply (le_div_iff₀ (metricTrace_pos hp hq x)).mpr
    rw [neg_mul, neg_le_neg_iff]
    exact hr.trans (le_mul_of_one_le_right hR hs)
  linarith only [hl,h,hr']

/-- A uniform second-order estimate up to the oscillation of the potential.
This version does not prescribe the volume, only its upper bound and the
upper bound on the background trace of the Ricci form. -/
theorem trace_estimate [NeZero n] (hp : IsKahler p) (R D : ℝ) (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q),
      q = p + ddC n X u → (∀ x, metricTrace hp (ricciForm q hq) x ≤ R) →
      (∀ x, relativeDet hp q x ≤ D) → ∀ (m : ℝ), (∀ x, m ≤ u x) →
      ∀ x, metricTrace hp q x ≤ B * Real.exp (A * (u x - m)) := by
  obtain ⟨C,hC,h⟩ := elliptic_log_trace hp
  let A := C + 1
  let B := max 1 ((A * (n:ℝ) + R) ^ (n-1) / ((n-1).factorial:ℝ) * D)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨A,B,hA,hB,?_⟩
  intro u q hq he hr hd m hm x
  let F := logMetricTrace hp hq - A • u
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ x⟩
    F.contMDiff.continuous.continuousOn
  have ht : metricTrace hp q y ≤ B := by
    rcases le_total (metricTrace hp q y) 1 with hlow | hhigh
    · exact hlow.trans (le_max_left _ _)
    have hrev := reverse_at_max hp hq u he y (h _ hq y) (hr y) hR (hy.isLocalMax univ_mem) hhigh
    have hdet := metricTrace_le_exp_log_ratio (NeZero.pos n) hp hq y
    rw [log_ratio, Real.exp_log (Mass.det_pos hp hq y)] at hdet
    refine hdet.trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (metricTrace_nonneg hq hp y) hrev _) (factorial_pos_real _).le)
      (hd y) (Mass.det_pos hp hq y).le
      (div_nonneg (pow_nonneg ((metricTrace_nonneg hq hp y).trans hrev) _) (factorial_pos_real _).le)
  have hx : Real.log (metricTrace hp q x) - A * u x ≤
      Real.log (metricTrace hp q y) - A * u y := hy (mem_univ x)
  rw [← Real.exp_log hB, ← Real.exp_add, ← Real.log_le_iff_le_exp (metricTrace_pos hp hq x)]
  linarith only [hx, Real.log_le_log (metricTrace_pos hp hq y) ht,
    mul_le_mul_of_nonneg_left (hm y) hA.le]

end KAWA.Yau
