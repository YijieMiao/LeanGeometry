module

public import RuledMeasure
public import RuledRadial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # KAWA Example 3.16, global volume and the intersection polynomial -/

public section
noncomputable section
namespace KAWA.Ruled

open MeasureTheory Set Polynomial
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

theorem weighted_volume {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    kahlerMetricVolume (weighted_kahler hr hs) = 2 * Real.pi ^ 2 * (r ^ 2 + 2 * r * s) := by
  rw [chart_volume]
  simp_rw [weighted_matrix,weighted_det,Complex.ofReal_re,ite_true]
  rw [radial_integral]
  ring

/-- Signed weights are obtained by translating along the Kähler ray with both
weights one, then using polynomial identity on an infinite open interval. -/
theorem weighted_top {w : ↥(closedForms 2 Surface)} (hw : IsKahler w) (r s : ℝ) :
    topPowerIntegral hw (r • ambientForm + s • baseForm) =
      4 * Real.pi ^ 2 * (r ^ 2 + 2 * r * s) := by
  obtain ⟨p,_,he,_⟩ := topPowerIntegral_variation hw (r • ambientForm + s • baseForm)
    (ambientForm + baseForm)
  let q : Polynomial ℝ := C (4 * Real.pi ^ 2) *
    ((C r + X) ^ 2 + C 2 * (C r + X) * (C s + X))
  have hq (t : ℝ) :
      q.eval t = 4 * Real.pi ^ 2 * ((r + t) ^ 2 + 2 * (r + t) * (s + t)) := by
    simp [q]
  have h : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Ioi_infinite (max (-r) (-s))).mono ?_
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp (mem_Ioi.mp ht)
    have hr : 0 < r + t := by linarith
    have hs : 0 < s + t := by linarith
    change p.eval t = q.eval t
    rw [he,hq,smul_add,add_add_add_comm,← add_smul,← add_smul,
      topPowerIntegral_eq_volume hw (weighted_kahler hr hs),
      ← kahlerMetricVolume,weighted_volume hr hs]
    norm_num [Nat.factorial]
    ring
  have h₀ := (he 0).symm.trans ((congrArg (eval 0) h).trans (hq 0))
  simpa using h₀

end KAWA.Ruled
