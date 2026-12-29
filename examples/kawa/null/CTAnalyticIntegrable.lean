module

public import CTLogModel
public import CTJensen
public import CTRegularRotate

/-! # Logarithmic integrability in all finite complex dimensions -/

public section
noncomputable section
namespace KAWA.CT
open Set Filter Metric MeasureTheory
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a : E} {R : ℝ}
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

theorem log_norm_integrable (hR : 0 < R) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall a R)) (ha : f a ≠ 0) :
    (∀ᵐ y ∂μ.restrict (closedBall a R), f y ≠ 0) ∧
    IntegrableOn (fun y ↦ Real.log ‖f y‖) (closedBall a R) μ := by
  obtain ⟨C,hC⟩ := angular_log_on_ball hf ha
  exact LocalRegularization.ae_ne_zero_and_integrableOn_log_norm μ hR hf.continuousOn hC

private theorem abs_log_bound {z : ℂ} {r : ℝ} (hz : z ≠ 0) (hr : ‖z‖ ^ 2 ≤ r) :
    ‖Real.log r‖ ≤ r + 2 * ‖Real.log ‖z‖‖ := by
  have hp := pow_pos (norm_pos_iff.mpr hz) 2
  have h := Real.log_le_log hp hr
  rw [Real.log_pow,Nat.cast_ofNat] at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [neg_le_abs (Real.log ‖z‖),abs_nonneg (Real.log ‖z‖),
    Real.log_le_sub_one_of_pos (hp.trans_le hr)]

theorem log_sum_integrable (hR : 0 < R) {N : ℕ} {f : Fin N → E → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall a R)) (ha : squareSum f a ≠ 0) :
    (∀ᵐ y ∂μ.restrict (closedBall a R), squareSum f y ≠ 0) ∧
    IntegrableOn (fun y ↦ Real.log (squareSum f y)) (closedBall a R) μ := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt squareSum_eq_zero.mpr ha)
  obtain ⟨hne,hint⟩ := log_norm_integrable μ hR (hf i) hi
  have hle (y : E) : ‖f i y‖ ^ 2 ≤ squareSum f y :=
    Finset.single_le_sum (f := fun j ↦ ‖f j y‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hc : ContinuousOn (squareSum f) (closedBall a R) :=
    continuousOn_finsetSum _ fun j _ ↦ (hf j).continuousOn.norm.pow _
  have hs := isCompact_closedBall a R
  refine ⟨hne.mono fun y hy ↦ ((pow_pos (norm_pos_iff.mpr hy) 2).trans_le (hle y)).ne',?_⟩
  have hh := (hc.integrableOn_compact (μ := μ) hs).add (hint.norm.const_mul (2:ℝ))
  exact hh.mono' (hc.aemeasurable hs.measurableSet).log.aestronglyMeasurable
    (hne.mono fun y hy ↦ abs_log_bound hy (hle y))

theorem model_integrable (hR : 0 < R) {N : ℕ} {f : Fin N → E → ℂ} {δ : ℝ}
    {g : E → ℝ} {u : E → WithBot ℝ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall a R))
    (hg : ContinuousOn g (closedBall a R))
    (he : ∀ y ∈ closedBall a R, u y = poleLog δ (squareSum f y) + ↑(g y))
    (ha : u a ≠ ⊥) :
    (∀ᵐ y ∂μ.restrict (closedBall a R), u y ≠ ⊥) ∧
    IntegrableOn (fun y ↦ (u y).unbotD 0) (closedBall a R) μ := by
  have hn : squareSum f a ≠ 0 := fun hz ↦ ha (by
    rw [he a (mem_closedBall_self hR.le),poleLog_bot.mpr hz,WithBot.bot_add])
  obtain ⟨hne,hlog⟩ := log_sum_integrable μ hR hf hn
  have hh : ∀ᵐ y ∂μ.restrict (closedBall a R), u y = ↑(δ * Real.log (squareSum f y) + g y) := by
    filter_upwards [hne,ae_restrict_mem measurableSet_closedBall] with y hy hmem
    rw [he y hmem,poleLog,ite_eq_right hy,WithBot.coe_add]
  refine ⟨hh.mono fun y hy ↦ hy.symm ▸ WithBot.coe_ne_bot,?_⟩
  have hi := (hlog.const_mul δ).add (hg.integrableOn_compact (μ := μ) (isCompact_closedBall _ _))
  apply hi.congr
  filter_upwards [hh] with y hy
  rw [hy,WithBot.unbotD_coe]
  rfl

end KAWA.CT
