module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A metric measure estimate for the proof of Lemma 5.21 (pp. 67–68)

The lower volume bound is an explicit hypothesis here. In the geometric
application one must still establish this bound uniformly over the fibers,
and derive the Lipschitz estimate from the fiber gradient estimate.
-/

public section

namespace KAWA

open MeasureTheory Metric Set Filter
open scoped NNReal Topology

/-- The integral of the deficit over a ball cannot exceed the total deficit. -/
private theorem ball_deficit_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {L : ℝ≥0} {F : X → ℝ} {h : ℝ}
    (hlip : LipschitzWith L F) (hint : Integrable F μ) (hmean : ∫ y, F y ∂μ = 0)
    (hupper : ∀ y, F y ≤ h) (x : X) (r : ℝ) :
    μ.real (ball x r) * (h - F x - L * r) ≤ μ.real univ * h := by
  have hd : Integrable (fun y ↦ h - F y) μ := (integrable_const h).sub hint
  calc
    _ = ∫ _ in ball x r, h - F x - L * r ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in ball x r, h - F y ∂μ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hd.integrableOn
        measurableSet_ball (fun y hy ↦ ?_)
      have hdist := hlip.dist_le_mul y x
      rw [Real.dist_eq] at hdist
      have hrad := mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg
      linarith only [(abs_le.mp hdist).2, hrad]
    _ ≤ ∫ y, h - F y ∂μ := setIntegral_le_integral hd
      (Eventually.of_forall fun y ↦ sub_nonneg.mpr (hupper y))
    _ = _ := by
      rw [integral_sub (integrable_const h) hint, hmean, sub_zero, integral_const, smul_eq_mul]

/-- Quantitative zero-mean estimate. The coefficient is independent of the
space, measure and function once the Lipschitz and volume bounds are fixed. -/
theorem abs_le_of_zero_mean {n : ℕ} {L : ℝ≥0} {b V h : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hh' : h ≤ 1)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hV : μ.real univ ≤ V)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 → b * r ^ (2 * n) ≤ μ.real (ball x r))
    {F : X → ℝ} (hlip : LipschitzWith L F) (hint : Integrable F μ)
    (hmean : ∫ y, F y ∂μ = 0) (hupper : ∀ y, F y ≤ h) (x : X) :
    |F x| ≤ (1 + L + V / b) * h ^ (1 / (2 * (n : ℝ) + 1)) := by
  let r := h ^ (1 / (2 * (n : ℝ) + 1))
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hr' : r ≤ 1 := Real.rpow_le_one hh.le hh' (by positivity)
  have hrpow : r ^ (2 * n + 1) = h := by
    simpa only [r, one_div, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using
      Real.rpow_inv_natCast_pow hh.le (Nat.succ_ne_zero (2 * n))
  have hV₀ : 0 ≤ V := measureReal_nonneg.trans hV
  have hratio := div_nonneg hV₀ hb.le
  apply abs_le.mpr
  constructor
  · by_contra! hneg
    have hd : V / b * r < h - F x - L * r := by
      linarith only [hneg, hh, hr]
    have hm : 0 < μ.real (ball x r) :=
      lt_of_lt_of_le (mul_pos hb (pow_pos hr _)) (hvol x r hr hr')
    have hbad : V * h < V * h := calc
      V * h = b * r ^ (2 * n) * (V / b * r) := by
        calc
          _ = (b * (V / b)) * r ^ (2 * n + 1) := by rw [hrpow, mul_div_cancel₀ _ hb.ne']
          _ = _ := by rw [pow_succ]; ring
      _ ≤ μ.real (ball x r) * (V / b * r) :=
        mul_le_mul_of_nonneg_right (hvol x r hr hr') (mul_nonneg hratio hr.le)
      _ < μ.real (ball x r) * (h - F x - L * r) := mul_lt_mul_of_pos_left hd hm
      _ ≤ μ.real univ * h := ball_deficit_le hlip hint hmean hupper x r
      _ ≤ _ := mul_le_mul_of_nonneg_right hV hh.le
    exact lt_irrefl _ hbad
  · have hhr : h ≤ r := hrpow ▸ pow_le_of_le_one hr.le hr' (Nat.succ_ne_zero (2 * n))
    exact (hupper x).trans (hhr.trans (le_mul_of_one_le_left hr.le
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right L.coe_nonneg) hratio)))

/-- A common threshold and coefficient work over an arbitrary family of fibers,
even if they have different underlying metric spaces. -/
theorem eventually_abs_le_of_zero_mean {n : ℕ} {L : ℝ≥0} {b V : ℝ} (hb : 0 < b)
    {Y : Type*} {X : Y → Type*} [∀ y, MetricSpace (X y)] [∀ y, MeasurableSpace (X y)]
    [∀ y, OpensMeasurableSpace (X y)] {μ : (y : Y) → Measure (X y)}
    [∀ y, IsFiniteMeasure (μ y)] (hV : ∀ y, (μ y).real univ ≤ V)
    (hvol : ∀ y, ∀ x : X y, ∀ r : ℝ, 0 < r → r ≤ 1 →
      b * r ^ (2 * n) ≤ (μ y).real (ball x r))
    {h : ℝ → ℝ} (hh : ∀ t ≥ 0, 0 < h t) (hlim : Tendsto h atTop (𝓝 0))
    {F : (y : Y) → ℝ → X y → ℝ}
    (hlip : ∀ y, ∀ t ≥ 0, LipschitzWith L (F y t))
    (hint : ∀ y, ∀ t ≥ 0, Integrable (F y t) (μ y))
    (hmean : ∀ y, ∀ t ≥ 0, ∫ x, F y t x ∂(μ y) = 0)
    (hupper : ∀ y, ∀ t ≥ 0, ∀ x, F y t x ≤ h t) :
    ∀ᶠ t in atTop, ∀ y, ∀ x : X y,
      |F y t x| ≤ (1 + L + V / b) * h t ^ (1 / (2 * (n : ℝ) + 1)) := by
  filter_upwards [eventually_ge_atTop 0, (tendsto_order.mp hlim).2 1 zero_lt_one]
    with t ht ht' y x
  exact abs_le_of_zero_mean hb (hh t ht) ht'.le (hV y) (hvol y) (hlip y t ht)
    (hint y t ht) (hmean y t ht) (hupper y t ht) x

end KAWA
