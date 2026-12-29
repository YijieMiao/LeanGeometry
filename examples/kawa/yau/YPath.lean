module

public import YTrace
public import Mathlib.Tactic.Positivity

/-! # Uniform constants for the continuity path of the Calabi conjecture -/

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

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] in
/-- A bound for a single fixed smooth scalar, used only for background data. -/
theorem bounded_smooth (g : FunR) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.contMDiff.continuous.continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun x ↦ (Real.norm_eq_abs _).symm.le.trans
    ((hC x (mem_univ _)).trans (le_max_right _ _))⟩

/-- Constant normalization drops out of the Ricci form along the full path. -/
theorem ricci_path (hp : IsKahler p) (hq : IsKahler q) (F : FunR)
    {s k : ℝ} (hk : 0 < k)
    (he : ∀ x, relativeDet hp q x = k * Real.exp (s * F x)) :
    ricciForm q hq = ricciForm p hp - s • ddC n X F := by
  have hh : volumeLogRatio (kahlerVolume q hq) (kahlerVolume p hp) =
      Real.log k • (1 : FunR) + s • F := by
    refine ContMDiffMap.ext fun x ↦ ?_
    rw [log_ratio, he, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
    exact congrArg (· + s * F x) (mul_one (Real.log k)).symm
  have hu : ddC n X (1 : FunR) = 0 :=
    ddC_zero_of_locally_constant 1 fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have h := ricciForm_sub hp hq
  rw [hh, map_add, map_smul, map_smul, hu, smul_zero, zero_add] at h
  rw [← h, sub_sub_cancel]

/-- Uniform log-density bounds including the unknown normalizing constant.
Only compactness and the maximum principle enter the estimate. -/
theorem path_log_bound [Nonempty X] (hp : IsKahler p) (F : FunR) {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (u : FunR) (hq : IsKahler q) (hu : q = p + ddC n X u)
    {s k : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hk : 0 < k)
    (he : ∀ x, relativeDet hp q x = k * Real.exp (s * F x)) :
    |Real.log k| ≤ C ∧ ∀ x, |Real.log (relativeDet hp q x)| ≤ 2*C := by
  have hf (x : X) : |s * F x| ≤ C := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hF x)
  have hlog (x : X) : Real.log (relativeDet hp q x) = Real.log k + s * F x := by
    rw [he, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hl : |Real.log k| ≤ C := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.contMDiff.continuous.continuousOn
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (-u).contMDiff.continuous.continuousOn
    have h₁ := density_le_at_max hp (b := p) u (hu ▸ hq) (hx.isLocalMax univ_mem)
    have hr : q + ddC n X (-u) = p := by rw [hu, map_neg, add_neg_cancel_right]
    have h₂ := density_le_at_max hp (b := q) (-u) (hr.symm ▸ hp) (hy.isLocalMax univ_mem)
    rw [← hu, self_density] at h₁
    rw [hr, self_density] at h₂
    have hl := Real.log_nonpos (Mass.det_pos hp hq x).le h₁
    have hr' := Real.log_nonneg h₂
    rw [hlog] at hl hr'
    exact abs_le.mpr ⟨by linarith only [hr', (abs_le.mp (hf y)).2],
      by linarith only [hl, (abs_le.mp (hf x)).1]⟩
  exact ⟨hl, fun x ↦ by rw [hlog, two_mul]; exact (abs_add_le _ _).trans (add_le_add hl (hf x))⟩

/-- Both constants are chosen solely from the background and the fixed
log-density function. They work for all parameters and smooth solutions. -/
theorem path_trace [NeZero n] [Nonempty X] (hp : IsKahler p) (F : FunR) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k → ∀ (u : FunR) (q : ↥(closedForms n X)),
        IsKahler q → q = p + ddC n X u →
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
        ∀ m : ℝ, (∀ x, m ≤ u x) →
        ∀ x, metricTrace hp q x ≤ B * Real.exp (A * (u x - m)) := by
  obtain ⟨C,_,hF⟩ := bounded_smooth F
  obtain ⟨R,hR,hr⟩ := bounded_smooth (metricTrace hp (ricciForm p hp))
  obtain ⟨D,hD,hd⟩ := bounded_smooth (metricTrace hp (ddC n X F))
  obtain ⟨A,B,hA,hB,ht⟩ := trace_estimate hp (R+D) (Real.exp (2*C)) (add_nonneg hR hD)
  refine ⟨A,B,hA,hB,?_⟩
  intro s hs k hk u q hq hu he
  apply ht u q hq hu
  · intro x
    rw [ricci_path hp hq F hk he, map_sub, map_smul]
    change metricTrace hp (ricciForm p hp) x - s * metricTrace hp (ddC n X F) x ≤ R + D
    have h : |s * metricTrace hp (ddC n X F) x| ≤ D := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hd x)
    linarith only [(abs_le.mp (hr x)).2, (abs_le.mp h).1]
  · intro x
    exact (Real.log_le_iff_le_exp (Mass.det_pos hp hq x)).mp
      (abs_le.mp ((path_log_bound hp F hF u hq hu hs hk he).2 x)).2

end KAWA.Yau
