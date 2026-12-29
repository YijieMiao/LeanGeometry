module

public import Mathlib.Analysis.Complex.Schwarz
import all DiscSchwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniformly bounded pseudohyperbolic displacement on the open disk

The maximum modulus principle applies to the difference from the identity
on smaller disks. Only the open disk matters, with no boundary values
or continuity assumptions at points of its unit circle.
-/

public section
noncomputable section
namespace KAWA.Uni

open Complex Set Filter Metric
open scoped Topology ComplexConjugate
local notation "D" => ball (0 : ℂ) 1

/-- Pseudohyperbolic separation of two points in the disk. -/
@[expose] def separation (z w : ℂ) : ℝ := ‖w - z‖ / ‖1 - conj z * w‖

theorem separation_lt_one {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    separation z w < 1 :=
  (div_lt_one (norm_pos_iff.mpr (disk_ne hz hw))).mpr (disk_strict hz hw)

private theorem move_back {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    move (-z) (move z w) = w := by
  have hz' : -z ∈ D := by simpa using hz
  have hn := disk_ne hz' (disk_maps hz hw)
  rw [move,div_eq_iff hn]
  have hm := disk_ne hz hw
  have ht : move z w * (1 - conj z * w) = w - z := div_mul_cancel₀ _ hm
  rw [map_neg]
  calc
    _ = move z w * (1 - conj z * w) + z + w * conj z * move z w := by ring
    _ = _ := by rw [ht]; ring

theorem separation_nonincreasing {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hm : MapsTo f D D) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    separation (f z) (f w) ≤ separation z w := by
  let g := move (f z) ∘ f ∘ move (-z)
  have hn : -z ∈ D := by simpa using hz
  have hg : DifferentiableOn ℂ g D :=
    (diff_move (hm hz)).comp (hf.comp (diff_move hn) (disk_maps hn))
      (hm.comp (disk_maps hn))
  have hg₀ : g 0 = 0 := by simp [g,move]
  have hgm : MapsTo g D (closedBall 0 1) :=
    ((disk_maps (hm hz)).comp (hm.comp (disk_maps hn))).mono_right ball_subset_closedBall
  have h := Complex.norm_le_norm_of_mapsTo_ball hg hgm hg₀
    (mem_ball_zero_iff.mp (disk_maps hz hw))
  simp only [g,Function.comp_apply,move_back hz hw] at h
  simp only [move,norm_div] at h
  exact h

theorem separation_preserved {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hg : DifferentiableOn ℂ g D) (hm : MapsTo f D D) (hn : MapsTo g D D)
    (hi : LeftInvOn g f D) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    separation (f z) (f w) = separation z w := by
  have h := separation_nonincreasing hg hn (hm hz) (hm hw)
  rw [hi hz,hi hw] at h
  exact le_antisymm (separation_nonincreasing hf hm hz hw) h

/-- Quantitative Euclidean decay at the boundary from a strict displacement bound. -/
theorem difference_le {c : ℝ} (hc : c < 1) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (h : separation z w ≤ c) : ‖w - z‖ ≤ c * (1 - ‖z‖ ^ 2) / (1 - c) := by
  have hc₀ : 0 ≤ c := le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _)) h
  have h₁ : ‖1 - conj z * w‖ ≤ (1 - ‖z‖ ^ 2) + ‖w - z‖ := by
    rw [show 1 - conj z * w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) - conj z * (w - z) by
      rw [ofReal_sub,ofReal_one,ofReal_pow,← conj_mul']
      ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (disk_factor hz).le,norm_mul, norm_conj]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le) _
  have h₂ := (div_le_iff₀ (norm_pos_iff.mpr (disk_ne hz hw))).mp h
  rw [le_div_iff₀ (sub_pos.mpr hc)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hc₀]

theorem disk_identity {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hm : MapsTo f D D)
    {c : ℝ} (hc : c < 1) (h : ∀ z ∈ D, separation z (f z) ≤ c) : EqOn f id D := by
  intro z hz
  have bound : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖f z - z‖ ≤ c * (1 - r ^ 2) / (1 - c) := by
    filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r hr
    have hsub := closedBall_subset_ball hr.2 (x := (0 : ℂ))
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hf.sub differentiableOn_id).diffContOnCl_ball hsub) ?_
      (subset_closure (mem_ball_zero_iff.mpr hr.1))
    intro w hw
    have hw' : w ∈ D := hsub (closure_ball_subset_closedBall (frontier_subset_closure hw))
    rw [frontier_ball _ (ne_of_gt ((norm_nonneg _).trans_lt hr.1)), mem_sphere, dist_zero_right] at hw
    exact hw ▸ difference_le hc hw' (hm hw') (h w hw')
  have hl : Tendsto (fun r : ℝ ↦ c * (1 - r ^ 2) / (1 - c)) (𝓝[<] 1) (𝓝 0) := by
    have hs : Continuous (fun r : ℝ ↦ c * (1 - r ^ 2) / (1 - c)) := by fun_prop
    simpa using (hs.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hl bound) (norm_nonneg _)))

end KAWA.Uni
