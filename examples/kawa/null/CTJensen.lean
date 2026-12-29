module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniform angular estimates for the integrability of a logarithmic pole -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter Metric MeasureTheory Real MeromorphicOn Function
open scoped Topology
set_option maxHeartbeats 950000
local notation "dθ" => (volume.restrict (Ioc 0 (2 * Real.pi)) : Measure ℝ)

private theorem unit_submean {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h0 : f 0 ≠ 0) :
    (2 * π) * Real.log ‖f 0‖ ≤ ∫ θ, Real.log ‖f (circleMap 0 1 θ)‖ ∂dθ := by
  have hh : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|) := by rwa [abs_one]
  have hb : Real.log ‖f 0‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) 0 1 := by
    rw [hh.circleAverage_log_norm h0,abs_one]
    apply le_add_of_nonneg_left
    apply finsum_nonneg
    intro z
    by_cases hz : z ∈ closedBall (0:ℂ) 1
    · apply mul_nonneg (by exact_mod_cast h.divisor_nonneg z)
      by_cases he : z = 0
      · simp [he]
      rw [one_mul,Real.log_inv,neg_nonneg]
      exact Real.log_nonpos (norm_nonneg _) (by simpa [dist_eq_norm'] using hz)
    rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    simp
  rw [circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le (by positivity),
    le_inv_mul_iff₀ (by positivity)] at hb
  exact hb

theorem angular_log {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1)) (h0 : f 0 ≠ 0)
    {M : ℝ} (hm : 1 ≤ M) (hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ M) :
    (∀ᵐ θ ∂dθ, f (circleMap 0 1 θ) ≠ 0) ∧
      IntegrableOn (fun θ ↦ Real.log ‖f (circleMap 0 1 θ)‖) (Ioc 0 (2 * π)) ∧
      (∫ θ, ‖Real.log ‖f (circleMap 0 1 θ)‖‖ ∂dθ) ≤
        (∫ _ : ℝ, 2 * Real.log M ∂dθ) - (2 * π) * Real.log ‖f 0‖ := by
  have hi : Integrable (fun θ ↦ Real.log ‖f (circleMap 0 1 θ)‖) dθ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
    apply MeromorphicOn.circleIntegrable_log_norm (f := f) (c := 0) (R := 1)
    rw [abs_one]
    exact (h.mono sphere_subset_closedBall).meromorphicOn
  refine ⟨?_,hi,?_⟩
  · have hh := (h.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall (0:ℂ) 1).isPreconnected).resolve_left fun he ↦ h0 (he (by simp))
    have hfin := (isCompact_closedBall (0:ℂ) 1).finite_sdiff_of_mem_codiscreteWithin hh
    rw [ae_iff]
    apply measure_mono_null _ ((hfin.countable.preimage_circleMap 0 one_ne_zero).measure_zero dθ)
    intro θ hθ
    exact ⟨sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ),hθ⟩
  · have hc : Integrable (fun _ : ℝ ↦ 2 * Real.log M) dθ := integrable_const _
    refine le_trans ?_ (sub_le_sub_left (unit_submean h h0) _)
    rw [← integral_sub hc hi]
    apply integral_mono hi.norm (hc.sub hi)
    intro θ
    have hle : Real.log ‖f (circleMap 0 1 θ)‖ ≤ Real.log M := by
      rcases eq_zero_or_norm_pos (f (circleMap 0 1 θ)) with he | hp
      · simpa [he] using Real.log_nonneg hm
      exact Real.log_le_log hp (hb _ (circleMap_mem_sphere _ zero_le_one _))
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [Real.log_nonneg hm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E} {R : ℝ}

theorem angular_log_on_ball [FiniteDimensional ℂ E] {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall a R)) (ha : f a ≠ 0) :
    ∃ C : ℝ, ∀ y ∈ closedBall a R,
      let g := fun θ : ℝ ↦ f (a + circleMap 0 1 θ • (y - a))
      (∀ᵐ θ ∂dθ, g θ ≠ 0) ∧
      IntegrableOn (fun θ ↦ Real.log ‖g θ‖) (Ioc 0 (2 * π)) ∧
      (∫ θ, ‖Real.log ‖g θ‖‖ ∂dθ) ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨(∫ _ : ℝ, 2 * Real.log (max 1 B) ∂dθ) - (2 * π) * Real.log ‖f a‖,?_⟩
  intro y hy
  let F : ℂ → E := fun z ↦ a + z • (y - a)
  have hm : MapsTo F (closedBall 0 1) (closedBall a R) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz hy ⊢
    rw [sub_zero] at hz
    simp only [F,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hy
  have hg : AnalyticOnNhd ℂ (f ∘ F) (closedBall 0 1) := by
    intro z hz
    apply (hf (F z) (hm hz)).comp
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have he : (f ∘ F) 0 = f a := by simp [F]
  have hj := angular_log hg (he ▸ ha : (f ∘ F) 0 ≠ 0) (le_max_left 1 B)
    fun z hz ↦ (hB _ (hm (sphere_subset_closedBall hz))).trans (le_max_right 1 B)
  rw [he] at hj
  exact hj

end KAWA.CT
