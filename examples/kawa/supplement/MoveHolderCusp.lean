module

public import MoveHolderLocal
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Sharpness of the exponent loss for spatial translations

On one closed coordinate ball in positive complex dimension the radial
cusp has a bounded parabolic Hölder graph. The cutoff is smooth and
supported strictly inside that ball. Small nonzero shifts retain a
difference quotient of magnitude two at the original and shifted cusps.
-/

public section
namespace KAWA
open Filter Set LeanGeometry
open scoped Topology ContDiff NNReal

variable {n : ℕ} {α : ℝ}
local notation "V" => (Fin n → ℂ)

private theorem cusp_rpow {E : Type*} [NormedAddCommGroup E]
    (hα : 0 < α) (hl : α < 1) (x y : E) :
    ‖‖x‖ ^ α - ‖y‖ ^ α‖ ≤ dist x y ^ α := by
  have h (x y : E) : ‖x‖ ^ α - ‖y‖ ^ α ≤ dist x y ^ α := by
    have hx : ‖x‖ ≤ dist x y + ‖y‖ := by
      rw [dist_eq_norm]
      exact sub_le_iff_le_add.mp (norm_sub_norm_le x y)
    exact sub_le_iff_le_add.mpr ((Real.rpow_le_rpow (norm_nonneg _) hx hα.le).trans
      (Real.rpow_add_le_add_rpow dist_nonneg (norm_nonneg _) hα.le hl.le))
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨h x y,(h y x).trans_eq (congrArg (· ^ α) (dist_comm y x))⟩

private theorem square_power {r : ℝ} (hr : 0 ≤ r) :
    (r ^ 2) ^ (α / 2) = r ^ α := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hr]
  congr 1
  ring

local notation "K₀" => (fun _ : Unit ↦ Metric.closedBall (0 : V) 1)
local notation "s₀" => ({()} : Finset Unit)

private theorem cusp_pieces (hα : 0 < α) (hl : α < 1) {f : V → V}
    (hf : LipschitzWith 2 f) (hm : MapsTo f (Metric.closedBall 0 1) (Metric.closedBall 0 1)) :
    ∃ u : ↥(chartPieces s₀ K₀ α), ∀ p : ChartPoints s₀ K₀,
      u.val.1 p = ‖f p.2.val.2‖ ^ α := by
  apply holderGraph.exists_of_bound (C := (2 : ℝ) ^ α)
  · intro p
    have h := hm p.2.property.2
    rw [Metric.mem_closedBall,dist_zero_right] at h
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h.trans (by norm_num)) hα.le
  · rintro ⟨i,p,q⟩
    let r := dist p.val.2 q.val.2
    let d := r ^ 2 + |p.val.1 - q.val.1|
    change ‖(‖f p.val.2‖ ^ α - ‖f q.val.2‖ ^ α) / d ^ (α/2)‖ ≤ _
    have hd : 0 ≤ d := add_nonneg (sq_nonneg _) (abs_nonneg _)
    rcases hd.eq_or_lt with he | h
    · rw [← he,Real.zero_rpow (by positivity : α / 2 ≠ 0),div_zero,norm_zero]
      positivity
    rw [norm_div,Real.norm_of_nonneg (Real.rpow_nonneg hd _),
      div_le_iff₀ (Real.rpow_pos_of_pos h _)]
    have ht := hf.dist_le_mul p.val.2 q.val.2
    rw [NNReal.coe_ofNat] at ht
    refine ((cusp_rpow hα hl _ _).trans (Real.rpow_le_rpow dist_nonneg ht hα.le)).trans ?_
    rw [Real.mul_rpow (by norm_num) dist_nonneg, ← square_power (α := α) (r := r) dist_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)) (by positivity)

/-- Even for a compactly supported deformation on a closed ball and a
time-independent function, same-exponent continuity can fail. -/
theorem spatial_shift_counterexample [NeZero n] (hα : 0 < α) (hl : α < 1) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ interior (Metric.closedBall (0 : V) 1) ∧
      (∀ᶠ z in 𝓝 0, χ z = 1) ∧
      ∃ b : V → ↥(chartPieces s₀ K₀ α),
        (∀ᶠ a in 𝓝 0, ∀ p : ChartPoints s₀ K₀,
          (b a).val.1 p = ‖p.2.val.2 + χ p.2.val.2 • a‖ ^ α) ∧
        (∀ᶠ a in 𝓝[≠] 0, 2 ≤ ‖b a - b 0‖) ∧ ¬ ContinuousAt b 0 := by
  obtain ⟨χ,hχ,hk,hb,hs,h1⟩ := exists_shift_cutoff
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds (0 : V) zero_lt_one))
  refine ⟨χ,hχ,hk,hb,hs,h1,?_⟩
  have he : ∀ᶠ a in 𝓝 (0 : V), ∃ u : ↥(chartPieces s₀ K₀ α),
      ∀ p : ChartPoints s₀ K₀, u.val.1 p = ‖p.2.val.2 + χ p.2.val.2 • a‖ ^ α := by
    filter_upwards [eventually_local_translation hχ hk hb] with a h
    obtain ⟨g,hg,_,_,hL,_,hU,_⟩ := h
    obtain ⟨u,hu⟩ := cusp_pieces hα hl hL (hU _ (hs.trans interior_subset)).mapsTo
    exact ⟨u,fun p ↦ by rw [hu,hg]⟩
  obtain ⟨S,hS,h⟩ := he.exists_mem
  choose! b hb' using h
  have ht : ∀ᶠ a in 𝓝[≠] (0 : V), 2 ≤ ‖b a - b 0‖ := by
    have hn := (continuous_neg.tendsto (0 : V))
    rw [neg_zero] at hn
    have hr := hn.eventually (h1.and (Metric.closedBall_mem_nhds (0 : V) zero_lt_one))
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hr,
      mem_nhdsWithin_of_mem_nhds hS] with a ha hneg has
    have ha' : a ≠ 0 := ha
    let i : ↥s₀ := ⟨(),by simp⟩
    let p : Icc (0 : ℝ) 1 ×ˢ K₀ i :=
      ⟨(0,0),⟨le_rfl,zero_le_one⟩,Metric.mem_closedBall_self zero_le_one⟩
    let q : Icc (0 : ℝ) 1 ×ˢ K₀ i :=
      ⟨(0,-a),⟨le_rfl,zero_le_one⟩,hneg.2⟩
    have hp := ((holderGraph.norm_le_iff (b a - b 0) (norm_nonneg _)).mp le_rfl).2 ⟨i,p,q⟩
    change ‖(((b a).val.1 ⟨i,p⟩ - (b 0).val.1 ⟨i,p⟩) -
      ((b a).val.1 ⟨i,q⟩ - (b 0).val.1 ⟨i,q⟩)) /
      (dist (0 : V) (-a) ^ 2 + |(0 : ℝ) - 0|) ^ (α / 2)‖ ≤ _ at hp
    simp only [hb' a has,hb' 0 (mem_of_mem_nhds hS),p,q,hneg.1,h1.self_of_nhds,
      one_smul,smul_zero,zero_add,add_zero,neg_add_cancel,norm_zero,Real.zero_rpow hα.ne',
      norm_neg,sub_zero,zero_sub,sub_neg_eq_add,dist_zero_left,abs_zero,
      square_power (norm_nonneg _)] at hp
    rw [← two_mul,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha') α).ne',
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
    exact hp
  refine ⟨b,eventually_iff_exists_mem.mpr ⟨S,hS,hb'⟩,ht,?_⟩
  intro hc
  have hl' := tendsto_iff_norm_sub_tendsto_zero.mp hc
  have hh := hl'.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))
  obtain ⟨a,ha,ha'⟩ := (ht.and (eventually_nhdsWithin_of_eventually_nhds hh)).exists
  exact (not_lt_of_ge ha) ha'

end KAWA
