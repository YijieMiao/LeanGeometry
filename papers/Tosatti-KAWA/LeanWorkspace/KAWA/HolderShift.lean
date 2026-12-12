module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-!
# Time translations in the proof of KAWA Theorem 3.5

On [0,1] the zero-filled right shift need not approximate a residual in
the same Hölder exponent. A bound in a higher exponent does imply
convergence, with a quantitative estimate valid also for Banach-valued data.
-/

public section
namespace KAWA

open Filter Set
open scoped NNReal ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Right translation with exactly the initial zero segment of KAWA, p. 15. -/
@[expose] noncomputable def rightTimeShift (ε : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if t ≤ ε then 0 else f (t - ε)

/-- The extended Hölder seminorm on [0,1]. The diagonal terms are zero,
and no boundedness needs to be postulated before taking the supremum. -/
@[expose] noncomputable def timeHolderSeminorm (β : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ⨆ x : Icc (0 : ℝ) 1, ⨆ y : Icc (0 : ℝ) 1,
    ENNReal.ofReal (‖f x - f y‖ / |x.val - y.val| ^ β)

/-- A cusp away from time zero, so that all initial jets vanish. -/
@[expose] noncomputable def holderCusp (β t : ℝ) : ℝ :=
  (max (t - 1/2) 0) ^ β

variable {β ε : ℝ}

theorem holderCusp_zero (hβ : 0 < β) {t : ℝ} (ht : t ≤ 1/2) :
    holderCusp β t = 0 := by
  rw [holderCusp, max_eq_right (sub_nonpos.mpr ht), Real.zero_rpow hβ.ne']

private theorem power_sub_le (hβ : 0 < β) (hβ' : β < 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ β - y ^ β ≤ |x-y| ^ β := by
  have h := Real.rpow_add_le_add_rpow (abs_nonneg (x - y)) hy hβ.le hβ'.le
  exact sub_le_iff_le_add.mpr ((Real.rpow_le_rpow hx
    (sub_le_iff_le_add.mp (le_abs_self (x-y))) hβ.le).trans h)

/-- Global Hölder continuity, with constant one. -/
theorem holderCusp_holder (hβ : 0 < β) (hβ' : β < 1) :
    HolderWith 1 ⟨β, hβ.le⟩ (holderCusp β) := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  change _ ≤ ENNReal.ofReal (dist x y) ^ β
  rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, Real.dist_eq, holderCusp, holderCusp]
  have hm := abs_max_sub_max_le_abs (x - 1/2) (y - 1/2) 0
  rw [sub_sub_sub_cancel_right] at hm
  refine le_trans ?_ (Real.rpow_le_rpow (abs_nonneg _) hm hβ.le)
  rw [abs_sub_le_iff]
  refine ⟨power_sub_le hβ hβ' (le_max_right _ _) (le_max_right _ _), ?_⟩
  rw [abs_sub_comm]
  exact power_sub_le hβ hβ' (le_max_right _ _) (le_max_right _ _)

/-- The increment is measured at two different times in [0,1]. -/
theorem holderCusp_quotient (hβ : 0 < β) (h : 0 < ε) (h' : ε ≤ 1/2) :
    let d := rightTimeShift ε (holderCusp β) - holderCusp β
    |d (1/2 + ε) - d (1/2)| / |(1/2 + ε) - 1/2| ^ β = 1 := by
  have h₁ : rightTimeShift ε (holderCusp β) (1/2 + ε) = 0 := by
    rw [rightTimeShift, ite_eq_right (by linarith : ¬(1/2 + ε ≤ ε)), add_sub_cancel_right,
      holderCusp_zero hβ le_rfl]
  have h₂ : rightTimeShift ε (holderCusp β) (1/2) = 0 := by
    unfold rightTimeShift
    split
    · rfl
    · exact holderCusp_zero hβ (sub_le_self _ h.le)
  have h₃ : holderCusp β (1/2 + ε) = ε ^ β := by
    rw [holderCusp, add_sub_cancel_left, max_eq_left h.le]
  dsimp only [Pi.sub_apply]
  rw [h₁, h₂, h₃, holderCusp_zero hβ le_rfl, sub_self, sub_zero, zero_sub, abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos h _), add_sub_cancel_left, abs_of_pos h,
    div_self (Real.rpow_pos_of_pos h β).ne']

/-- No arbitrarily small positive translation can make this seminorm small. -/
theorem holderCusp_shift_lower (hβ : 0 < β) (h : 0 < ε) (h' : ε ≤ 1/2) :
    1 ≤ timeHolderSeminorm β (rightTimeShift ε (holderCusp β) - holderCusp β) := by
  let x : Icc (0 : ℝ) 1 := ⟨1/2 + ε, by constructor <;> linarith⟩
  let y : Icc (0 : ℝ) 1 := ⟨1/2, by constructor <;> linarith⟩
  refine le_iSup_of_le x (le_iSup_of_le y ?_)
  rw [Real.norm_eq_abs]
  exact le_of_eq ((congrArg ENNReal.ofReal (holderCusp_quotient hβ h h')).trans
    ENNReal.ofReal_one).symm

/-- The assumption of Hölder continuity in the same exponent, even together
with vanishing near the initial time, does not imply translation continuity. -/
theorem holder_shift_counterexample (hβ : 0 < β) (hβ' : β < 1) :
    ∃ f : ℝ → ℝ, HolderWith 1 ⟨β, hβ.le⟩ f ∧ (∀ t ≤ 1/2, f t = 0) ∧
      ¬ Tendsto (fun ε ↦ timeHolderSeminorm β (rightTimeShift ε f - f))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨holderCusp β, holderCusp_holder hβ hβ', fun _ ht ↦ holderCusp_zero hβ ht, ?_⟩
  intro ht
  have hu := ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1/2) :=
    (nhdsGT_basis 0).mem_of_mem (show (0 : ℝ) < 1/2 by linarith)
  obtain ⟨ε, h, h'⟩ := (hs.and hu).exists
  exact not_lt_of_ge (holderCusp_shift_lower hβ h.1 h.2.le) h'

variable {f : ℝ → E} {C γ : ℝ≥0}

/-- Clamping at the initial time agrees with extending the residual by zero. -/
theorem rightTimeShift_clamp (h0 : f 0 = 0) (ε t : ℝ) :
    rightTimeShift ε f t = f (max (t - ε) 0) := by
  unfold rightTimeShift
  split
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr h), h0]
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

private theorem clamp_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) :
    max (t - ε) 0 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le ((sub_le_self _ hε).trans ht.2) zero_le_one⟩

/-- The uniform error is at most C ε^γ, including the initial zero segment. -/
theorem norm_timeShift_sub_le (hf : HolderOnWith C γ f (Icc 0 1)) (h0 : f 0 = 0)
    (hε : 0 ≤ ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(rightTimeShift ε f - f) x‖ ≤ (C : ℝ) * ε ^ (γ : ℝ) := by
  rw [Pi.sub_apply, rightTimeShift_clamp h0, ← dist_eq_norm_sub]
  apply hf.dist_le_of_le (clamp_mem hx hε) hx
  rw [Real.dist_eq]
  have h := abs_max_sub_max_le_abs (x-ε) x 0
  rw [max_eq_left hx.1, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hε] at h
  exact h

private theorem norm_timeShift_increment (hf : HolderOnWith C γ f (Icc 0 1))
    (h0 : f 0 = 0) (hε : 0 ≤ ε) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖(rightTimeShift ε f - f) x - (rightTimeShift ε f - f) y‖ ≤
      2 * (C : ℝ) * |x-y| ^ (γ : ℝ) := by
  simp only [Pi.sub_apply, rightTimeShift_clamp h0]
  rw [sub_sub_sub_comm, mul_assoc, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← dist_eq_norm_sub]
    apply hf.dist_le_of_le (clamp_mem hx hε) (clamp_mem hy hε)
    rw [Real.dist_eq]
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-ε) (y-ε) 0
  · rw [← dist_eq_norm_sub, ← Real.dist_eq]
    exact hf.dist_le hx hy

/-- At the original exponent the difference still belongs to the Hölder space,
but this bound need not become small with ε. -/
theorem holderOnWith_timeShift_sub (hf : HolderOnWith C γ f (Icc 0 1))
    (h0 : f 0 = 0) (hε : 0 ≤ ε) :
    HolderOnWith (2*C) γ (rightTimeShift ε f - f) (Icc 0 1) := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm_sub, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
  exact norm_timeShift_increment hf h0 hε hx hy

/-- A quantitative interpolation inequality. For short spacings use the
Hölder bound on both translated and untranslated increments. For larger
spacings use the uniform translation bound twice. -/
theorem timeShift_increment_le (hβ : 0 < β) (hγ : β < (γ : ℝ))
    (hf : HolderOnWith C γ f (Icc 0 1)) (h0 : f 0 = 0) (hε : 0 ≤ ε)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖(rightTimeShift ε f - f) x - (rightTimeShift ε f - f) y‖ ≤
      2 * (C : ℝ) * ε ^ ((γ : ℝ) - β) * |x-y| ^ β := by
  have hδ := sub_pos.mpr hγ
  have hC := mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) C.coe_nonneg
  have hpow {a : ℝ} (ha : 0 ≤ a) :
      a ^ (γ : ℝ) = a ^ ((γ : ℝ) - β) * a ^ β := by
    rw [← Real.rpow_add_of_nonneg ha hδ.le hβ.le, sub_add_cancel]
  rcases le_total |x-y| ε with hs | hs
  · refine (norm_timeShift_increment hf h0 hε hx hy).trans ?_
    rw [hpow (abs_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hs hδ.le) hC)
      (Real.rpow_nonneg (abs_nonneg _) _)
  · refine (norm_sub_le _ _).trans ((add_le_add (norm_timeShift_sub_le hf h0 hε hx)
      (norm_timeShift_sub_le hf h0 hε hy)).trans ?_)
    rw [← two_mul, ← mul_assoc, hpow hε, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε hs hβ.le)
      (mul_nonneg hC (Real.rpow_nonneg hε _))

/-- The higher exponent may equal one, and need not be fixed in advance. -/
theorem timeHolderSeminorm_shift_le (hβ : 0 < β) (hγ : β < (γ : ℝ))
    (hf : HolderOnWith C γ f (Icc 0 1)) (h0 : f 0 = 0) (hε : 0 ≤ ε) :
    timeHolderSeminorm β (rightTimeShift ε f - f) ≤
      ENNReal.ofReal (2 * (C : ℝ) * ε ^ ((γ : ℝ) - β)) := by
  refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
  by_cases hxy : x.val = y.val
  · simp only [hxy, sub_self, norm_zero, zero_div, ENNReal.ofReal_zero, zero_le]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) β)).mpr
    (timeShift_increment_le hβ hγ hf h0 hε x.property y.property)

theorem timeHolderSeminorm_shift_tendsto (hβ : 0 < β) (hγ : β < (γ : ℝ))
    (hf : HolderOnWith C γ f (Icc 0 1)) (h0 : f 0 = 0) :
    Tendsto (fun ε ↦ timeHolderSeminorm β (rightTimeShift ε f - f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hδ := sub_pos.mpr hγ
  have ht : Tendsto (fun ε : ℝ ↦ 2 * (C : ℝ) * ε ^ ((γ : ℝ) - β))
      (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hδ.le).const_mul (2 * (C : ℝ))
    simpa only [Real.zero_rpow hδ.ne', mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0))
  have hu := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact timeHolderSeminorm_shift_le hβ hγ hf h0 (le_of_lt hε)

theorem timeHolderSeminorm_shift_lipschitz (hβ : 0 < β) (hβ' : β < 1)
    (hf : LipschitzOnWith C f (Icc 0 1)) (h0 : f 0 = 0) :
    Tendsto (fun ε ↦ timeHolderSeminorm β (rightTimeShift ε f - f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  timeHolderSeminorm_shift_tendsto hβ (γ := 1) (by simpa using hβ') hf.holderOnWith h0

end KAWA
