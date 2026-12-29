module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Schwarz–Pick identity for holomorphic disk automorphisms

For KAWA Example 3.14, prove invariance of the Poincaré coefficient
directly from a holomorphic self-map of the open disk and a holomorphic
left inverse there. Both maps are arbitrary off the disk.
-/

public section
noncomputable section
namespace KAWA
open Complex Set Filter Metric
open scoped Topology ComplexConjugate

local notation "D" => ball (0 : ℂ) 1

private def move (a w : ℂ) := (w - a) / (1 - conj a * w)

private theorem disk_factor {a : ℂ} (ha : a ∈ D) : 0 < 1 - ‖a‖ ^ 2 := by
  rw [mem_ball, dist_zero_right] at ha
  nlinarith [norm_nonneg a]

private theorem disk_strict {a w : ℂ} (ha : a ∈ D) (hw : w ∈ D) :
    ‖w - a‖ < ‖1 - conj a * w‖ := by
  have he : ‖1 - conj a * w‖ ^ 2 - ‖w - a‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re,
      one_im, mul_re, mul_im, conj_re, conj_im]
    ring
  nlinarith [mul_pos (disk_factor ha) (disk_factor hw), norm_nonneg (1 - conj a * w)]

private theorem disk_ne {a w : ℂ} (ha : a ∈ D) (hw : w ∈ D) : 1 - conj a * w ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (disk_strict ha hw))

private theorem disk_maps {a : ℂ} (ha : a ∈ D) : MapsTo (move a) D D := by
  intro w hw
  rw [mem_ball, dist_zero_right, move, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (disk_ne ha hw))).mpr (disk_strict ha hw)

private theorem disk_deriv {a w : ℂ} (ha : a ∈ D) (hw : w ∈ D) :
    HasDerivAt (move a) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - conj a * w) ^ 2) w := by
  have h₁ : HasDerivAt (fun z ↦ z - a) 1 w := (hasDerivAt_id' w).sub_const a
  have h₂ : HasDerivAt (fun z ↦ 1 - conj a * z) (-(conj a)) w := by
    simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (conj a)).const_sub 1
  convert h₁.div h₂ (disk_ne ha hw) using 1
  · rfl
  rw [ofReal_sub, ofReal_one, ofReal_pow, ← conj_mul']
  ring

private theorem move_in {a : ℂ} (ha : a ∈ D) :
    HasDerivAt (move (-a)) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
  have hn : -a ∈ D := by simpa using ha
  simpa using disk_deriv hn (show (0 : ℂ) ∈ D from mem_ball_self zero_lt_one)

private theorem move_out {a : ℂ} (ha : a ∈ D) :
    HasDerivAt (move a) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹) a := by
  have hn : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (disk_factor ha).ne'
  have h := disk_deriv ha ha
  rw [show 1 - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by
    rw [ofReal_sub, ofReal_one, ofReal_pow, conj_mul']] at h
  convert h using 1
  field_simp

private theorem diff_move {a : ℂ} (ha : a ∈ D) : DifferentiableOn ℂ (move a) D :=
  fun _ hw ↦ (disk_deriv ha hw).differentiableAt.differentiableWithinAt

private theorem disk_pick {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hm : MapsTo g D D) {a : ℂ} (ha : a ∈ D) :
    ‖deriv g a‖ * (1 - ‖a‖ ^ 2) ≤ 1 - ‖g a‖ ^ 2 := by
  let f := move (g a) ∘ g ∘ move (-a)
  have hn : -a ∈ D := by simpa using ha
  have hin : move (-a) 0 = a := by simp [move]
  have hf : DifferentiableOn ℂ f D :=
    (diff_move (hm ha)).comp (hg.comp (diff_move hn) (disk_maps hn))
      (hm.comp (disk_maps hn))
  have h₀ : f 0 = 0 := by simp [f, move]
  have hfm : MapsTo f D (closedBall (f 0) 1) := by
    rw [h₀]
    exact ((disk_maps (hm ha)).comp (hm.comp (disk_maps hn))).mono_right ball_subset_closedBall
  have h₁ := Complex.norm_deriv_le_one_of_mapsTo_ball hf hfm zero_lt_one
  have hg' := (hg.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hd : HasDerivAt f ((((1 - ‖g a‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (deriv g a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ))) 0 :=
    (move_out (hm ha) |>.comp_of_eq 0 (hg'.comp_of_eq 0 (move_in ha) hin.symm) (by simp [hin]))
  rw [hd.deriv, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (disk_factor (hm ha)).le, Real.norm_of_nonneg (disk_factor ha).le,
    inv_mul_le_iff₀ (disk_factor (hm ha)), mul_one] at h₁
  exact h₁

/-- Disk self-maps with a holomorphic left inverse are isometries of
the Poincaré metric in the normalization of KAWA Example 3.14. -/
theorem disc_schwarz_pick {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hh : DifferentiableOn ℂ h D) (hgm : MapsTo g D D) (hhm : MapsTo h D D)
    (hi : LeftInvOn h g D) {a : ℂ} (ha : a ∈ D) :
    ‖deriv g a‖ * (1 - ‖a‖ ^ 2) = 1 - ‖g a‖ ^ 2 := by
  have hb := hgm ha
  have he : h ∘ g =ᶠ[𝓝 a] id := (isOpen_ball.eventually_mem ha).mono fun _ hz ↦ hi hz
  have h₁ := (hg.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have h₂ := (hh.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  have hd : deriv h (g a) * deriv g a = 1 := by
    rw [← (h₂.comp a h₁).deriv, he.deriv_eq, deriv_id]
  have hx := disk_pick hh hhm hb
  rw [hi ha] at hx
  have hw := mul_le_mul_of_nonneg_left hx (norm_nonneg (deriv g a))
  rw [← mul_assoc, mul_comm ‖deriv g a‖, ← norm_mul, hd, norm_one, one_mul] at hw
  exact le_antisymm (disk_pick hg hgm ha) hw

end KAWA
