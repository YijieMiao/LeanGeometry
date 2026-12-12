module

public import LeanWorkspace.KAWA.VolumeGrowth
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Power bounds without a sign assumption on individual coefficients -/

public section
namespace KAWA.VolumeGrowth
open Polynomial Filter Set
open scoped Topology

/-- The same leading term works with the denominators tᵈ and (t + 1)ᵈ. -/
theorem ratio_tendsto_leading (p : ℝ[X]) (hp : p ≠ 0) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ p.eval t / (t + a) ^ p.natDegree) atTop (𝓝 p.leadingCoeff) := by
  have hd : p.degree = ((X + C a) ^ p.natDegree).degree := by
    rw [degree_eq_natDegree hp, degree_pow, degree_X_add_C, nsmul_eq_mul, mul_one]
  simpa only [eval_pow, eval_add, eval_X, eval_C, leadingCoeff_pow,
    leadingCoeff_X_add_C, one_pow, div_one] using
    div_tendsto_atTop_leadingCoeff_div_of_degree_eq hd

/-- For a polynomial strictly positive on the closed half-line, one
two-sided comparison constant works down to the initial time. -/
theorem positive_polynomial_bounds (p : ℝ[X]) (h : ∀ t : ℝ, 0 ≤ t → 0 < p.eval t) :
    0 < p.leadingCoeff ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      C⁻¹ * (t + 1)^p.natDegree ≤ p.eval t ∧ p.eval t ≤ C * (t + 1)^p.natDegree := by
  have hp : p ≠ 0 := fun he ↦ by simpa [he] using h 0 le_rfl
  let r := fun t : ℝ ↦ p.eval t / (t + 1)^p.natDegree
  have hr : Tendsto r atTop (𝓝 p.leadingCoeff) := ratio_tendsto_leading p hp 1
  have pr (t : ℝ) (ht : 0 ≤ t) : 0 < r t := div_pos (h t ht) (by positivity)
  have pos : 0 < p.leadingCoeff := lt_of_le_of_ne
    (ge_of_tendsto hr ((eventually_ge_atTop 0).mono fun t ht ↦ (pr t ht).le))
    (leadingCoeff_ne_zero.mpr hp).symm
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((hr.eventually (lt_mem_nhds
    (show p.leadingCoeff / 2 < p.leadingCoeff by linarith))).and
    (hr.eventually (gt_mem_nhds (show p.leadingCoeff < p.leadingCoeff + 1 by linarith))))
  have ne : (Icc 0 (max 0 u)).Nonempty := nonempty_Icc.mpr (le_max_left _ _)
  have hc : ContinuousOn r (Icc 0 (max 0 u)) :=
    p.continuous.continuousOn.div ((continuous_id.add continuous_const).pow _).continuousOn
      (fun x hx ↦ (pow_pos (add_pos_of_nonneg_of_pos hx.1 zero_lt_one) _).ne')
  obtain ⟨a,ha,hl⟩ := isCompact_Icc.exists_isMinOn ne hc
  obtain ⟨b,_,hh⟩ := isCompact_Icc.exists_isMaxOn ne hc
  let L := min (r a) (p.leadingCoeff / 2)
  let U := max (r b) (p.leadingCoeff + 1)
  have pl : 0 < L := lt_min (pr a ha.1) (half_pos pos)
  refine ⟨pos, max L⁻¹ U, lt_of_lt_of_le (inv_pos.mpr pl) (le_max_left _ _), fun t ht ↦ ?_⟩
  have hrt : L ≤ r t ∧ r t ≤ U := by
    rcases le_total t (max 0 u) with ht'|ht'
    · exact ⟨(min_le_left _ _).trans (hl ⟨ht,ht'⟩), (hh ⟨ht,ht'⟩).trans (le_max_left _ _)⟩
    · obtain ⟨h₁,h₂⟩ := hu t ((le_max_right _ _).trans ht')
      exact ⟨(min_le_right _ _).trans h₁.le, h₂.le.trans (le_max_right _ _)⟩
  have ht' : 0 < (t + 1)^p.natDegree := by positivity
  exact ⟨(le_div_iff₀ ht').mp ((inv_le_of_inv_le₀ pl (le_max_left _ _)).trans hrt.1),
    (div_le_iff₀ ht').mp (hrt.2.trans (le_max_right _ _))⟩

end KAWA.VolumeGrowth
