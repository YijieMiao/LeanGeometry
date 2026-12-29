/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-! # Injective entire functions

Extracted and adapted for Lean 4.36 from Will (Ziang) Li, RiemannDynamics
b3fa37cc0f18a23ea66b654ea3f73eb472129010, QC/MRMT/Uniqueness.lean.
The quasiconformal applications and dependencies are omitted.
-/

set_option maxHeartbeats 1300000

open MeasureTheory Complex Filter
open scoped ENNReal NNReal Topology

namespace RiemannDynamics

/-- **An injective entire function is affine**: `f = a·z + c` with `a ≠ 0`. The
singularity at infinity is not essential (Casorati–Weierstrass against openness of
the image), so `f` is a polynomial, and injectivity forces degree one. -/
theorem eq_affine_of_differentiable_of_injective {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hinj : Function.Injective f) :
    ∃ a c : ℂ, a ≠ 0 ∧ f = fun z => a * z + c := by
  classical
  -- `f` is nonconstant.
  have hne : f 0 ≠ f 1 := fun h => zero_ne_one (hinj h)
  -- Open mapping theorem: `f` is an open map.
  have hopen : IsOpenMap f := by
    have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ =>
      hf.differentiableOn.analyticAt Filter.univ_mem
    rcases hA.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
    · exact absurd ((hw 0).trans (hw 1).symm) hne
    · exact h
  set c : ℂ := f 0 with hc_def
  -- The image of the unit ball is open, so it contains a ball `B(c, ε)`; by
  -- injectivity `f` omits this ball on `{‖z‖ ≥ 1}`.
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball c ε ⊆ f '' Metric.ball 0 1 :=
    Metric.isOpen_iff.mp (hopen _ Metric.isOpen_ball) c
      ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  have hfar : ∀ z : ℂ, 1 ≤ ‖z‖ → ε ≤ ‖f z - c‖ := by
    intro z hz
    by_contra hlt
    have hlt' : ‖f z - c‖ < ε := not_le.mp hlt
    obtain ⟨w, hw, hwz⟩ := hball (by rwa [Metric.mem_ball, dist_eq_norm])
    rw [hinj hwz] at hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    linarith
  have hgne : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ε ≤ ‖f w⁻¹ - c‖ := by
    intro w hw1 hw0
    apply hfar
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw1.le
  -- The reciprocal `g` of `f(1/w) - c` is differentiable and bounded on the
  -- punctured unit ball.
  set g : ℂ → ℂ := fun w => (f w⁻¹ - c)⁻¹ with hg_def
  have hgval : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → f w⁻¹ - c ≠ 0 := by
    intro w hw1 hw0 h0
    have := hgne w hw1 hw0
    rw [h0, norm_zero] at this
    linarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1 \ {0}) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by
      have := hw.1; rwa [Metric.mem_ball, dist_zero_right] at this
    have hw0 : w ≠ 0 := hw.2
    have h1 : DifferentiableAt ℂ (fun w : ℂ => f w⁻¹ - c) w :=
      ((hf w⁻¹).comp w (differentiableAt_inv hw0)).sub_const c
    exact (h1.inv (hgval w hw1 hw0)).differentiableWithinAt
  have hg_bdd : BddAbove ((norm ∘ g) '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro x ⟨w, ⟨hw1, hw0⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hw1
    have hw0' : w ≠ 0 := hw0
    simp only [Function.comp_apply, hg_def, norm_inv]
    exact inv_anti₀ hε (hgne w hw1 hw0')
  -- Removable singularity: extend `g` holomorphically across `0`.
  set G : ℂ → ℂ := Function.update g 0 (Filter.limUnder (𝓝[≠] (0 : ℂ)) g) with hG_def
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds 0 one_pos) hg_diff hg_bdd
  have hG_an : AnalyticAt ℂ G 0 := hG_diff.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  have hGg : ∀ w : ℂ, w ≠ 0 → G w = g w := fun w hw => Function.update_of_ne hw _ _
  -- `G` does not vanish identically near `0`, so it has finite analytic order `m`.
  have hG_ne_top : analyticOrderAt G 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro hev
    have hev' : ∀ᶠ w in 𝓝[≠] (0 : ℂ), G w = 0 := hev.filter_mono nhdsWithin_le_nhds
    have hball1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ Metric.ball (0 : ℂ) 1 :=
      Filter.eventually_mem_set.mpr (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos))
    have hne0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 :=
      Filter.eventually_mem_set.mpr self_mem_nhdsWithin
    obtain ⟨w, hGw, hw1, hw0⟩ := (hev'.and (hball1.and hne0)).exists
    rw [Metric.mem_ball, dist_zero_right] at hw1
    rw [hGg w hw0, hg_def] at hGw
    exact inv_ne_zero (hgval w hw1 hw0) hGw
  obtain ⟨m, hm⟩ : ∃ m : ℕ, analyticOrderAt G 0 = (m : ℕ∞) := by
    lift analyticOrderAt G 0 to ℕ using hG_ne_top with m hm
    exact ⟨m, rfl⟩
  obtain ⟨u, hu_an, hu0, hdecomp⟩ := (hG_an.analyticOrderAt_eq_natCast).mp hm
  have hu0norm : (0 : ℝ) < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hu_lower : ∀ᶠ w in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u w‖ :=
    hu_an.continuousAt.norm.eventually (eventually_gt_nhds (half_lt_self hu0norm))
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp (hdecomp.and hu_lower)
  -- Growth bound: `‖f z‖ ≤ C‖z‖^m` for `‖z‖ ≥ R₀`.
  set r : ℝ := min δ 1 with hr_def
  have hr : 0 < r := lt_min hδ one_pos
  have hr1 : r ≤ 1 := min_le_right δ 1
  set C : ℝ := 2 / ‖u 0‖ + ‖c‖ with hC_def
  have hC : 0 < C := by positivity
  set R₀ : ℝ := 2 / r with hR₀_def
  have hR₀1 : 1 ≤ R₀ := by
    rw [hR₀_def, le_div_iff₀ hr]
    linarith
  have hgrow : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ m := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := le_trans hR₀1 hz
    have hz_pos : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le one_pos hz1
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    set w : ℂ := z⁻¹ with hw_def
    have hw0 : w ≠ 0 := inv_ne_zero hz0
    have hwz : w⁻¹ = z := inv_inv z
    have hwnorm : ‖w‖ = ‖z‖⁻¹ := norm_inv z
    have hwr : ‖w‖ < r := by
      have h1 : r⁻¹ < ‖z‖ := by
        have h2 : r⁻¹ < R₀ := by
          rw [hR₀_def, inv_eq_one_div]
          gcongr
          norm_num
        exact lt_of_lt_of_le h2 hz
      rw [hwnorm]
      exact (inv_lt_comm₀ hz_pos hr).mpr h1
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hwr hr1
    obtain ⟨hGw, huw⟩ := hδp (by rw [dist_zero_right]; exact lt_of_lt_of_le hwr (min_le_left δ 1))
    rw [sub_zero, smul_eq_mul, hGg w hw0] at hGw
    -- `(f z - c)⁻¹ = w^m u(w)`, hence `‖f z - c‖ ≤ (2/‖u 0‖)‖z‖^m`.
    have hval : (f z - c)⁻¹ = w ^ m * u w := by
      rw [← hwz, ← hGw, hg_def]
    have hkey : f z - c = (w ^ m * u w)⁻¹ := by rw [← hval, inv_inv]
    have h1 : ‖f z - c‖ = ‖z‖ ^ m * ‖u w‖⁻¹ := by
      rw [hkey, norm_inv, norm_mul, norm_pow, mul_inv, hwnorm, inv_pow, inv_inv]
    have h2 : ‖u w‖⁻¹ ≤ 2 / ‖u 0‖ := by
      rw [← inv_div ‖u 0‖ 2]
      exact inv_anti₀ (by positivity) huw.le
    have hub : ‖f z - c‖ ≤ ‖z‖ ^ m * (2 / ‖u 0‖) := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg z) m)
    have hpow1 : 1 ≤ ‖z‖ ^ m := one_le_pow₀ hz1
    have hsplit : f z = (f z - c) + c := by ring
    calc ‖f z‖ = ‖(f z - c) + c‖ := by rw [← hsplit]
      _ ≤ ‖f z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖z‖ ^ m * (2 / ‖u 0‖) + ‖c‖ := by linarith
      _ ≤ ‖z‖ ^ m * (2 / ‖u 0‖) + ‖z‖ ^ m * ‖c‖ := by
          nlinarith [norm_nonneg c]
      _ = C * ‖z‖ ^ m := by rw [hC_def]; ring
  -- Cauchy estimates: all Taylor coefficients above `m` vanish.
  have hvanish : ∀ n : ℕ, m < n → iteratedDeriv n f 0 = 0 := by
    intro n hn
    have key : ∀ R : ℝ, R₀ ≤ R →
        ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * (C * R ^ m) / R ^ n := by
      intro R hR
      have hRpos : 0 < R := lt_of_lt_of_le (by linarith) hR
      apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hRpos hf.diffContOnCl
      intro z hz
      rw [mem_sphere_iff_norm, sub_zero] at hz
      calc ‖f z‖ ≤ C * ‖z‖ ^ m := hgrow z (by rw [hz]; exact hR)
        _ = C * R ^ m := by rw [hz]
    have htend : Filter.Tendsto (fun R : ℝ => (n.factorial : ℝ) * (C * R ^ m) / R ^ n)
        Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun R : ℝ => ((n.factorial : ℝ) * C) * (R ^ m / R ^ n))
          Filter.atTop (𝓝 (((n.factorial : ℝ) * C) * 0)) :=
        (tendsto_pow_div_pow_atTop_zero hn).const_mul _
      rw [mul_zero] at h0
      exact h0.congr fun R => by ring
    have hle : ‖iteratedDeriv n f 0‖ ≤ 0 :=
      ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨R₀, key⟩)
    exact norm_le_zero_iff.mp hle
  -- Hence `f` is a polynomial of degree at most `m`.
  set p : Polynomial ℂ := ∑ n ∈ Finset.range (m + 1),
    Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * Polynomial.X ^ n with hp_def
  have hfp : ∀ z : ℂ, f z = p.eval z := by
    intro z
    have htay : ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ n = f z := by
      simpa using Complex.taylorSeries_eq_of_entire' 0 z hf
    have hsum : ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ n
        = ∑ n ∈ Finset.range (m + 1), (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ n := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [hvanish n hn]
      ring
    rw [← htay, hsum, hp_def, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  -- Injectivity forces degree one, via the fiber of `f` over `c = f 0`:
  -- `p - C c` splits with all roots equal to `0`, so `f z = a z^N + c`.
  set N : ℕ := p.natDegree with hN_def
  have hN0 : N ≠ 0 := by
    intro h
    apply hne
    have hpc := Polynomial.eq_C_of_natDegree_eq_zero (hN_def ▸ h)
    rw [hc_def, hfp 0, hfp 1, hpc]
    simp
  set q : Polynomial ℂ := p - Polynomial.C c with hq_def
  have hqdeg : q.natDegree = N := Polynomial.natDegree_sub_C
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hqdeg
    exact hN0 hqdeg.symm
  have hcard : q.roots.card = q.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q)
  have hroots : ∀ x ∈ q.roots, x = 0 := by
    intro x hx
    have hrx := Polynomial.isRoot_of_mem_roots hx
    rw [Polynomial.IsRoot, hq_def, Polynomial.eval_sub, Polynomial.eval_C] at hrx
    apply hinj
    rw [hfp x, ← hc_def]
    linear_combination hrx
  have hrepl : q.roots = Multiset.replicate N 0 :=
    Multiset.eq_replicate.mpr ⟨hcard.trans hqdeg, hroots⟩
  have hfact := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hrepl, Multiset.map_replicate, Multiset.prod_replicate, Polynomial.C_0,
    sub_zero] at hfact
  set a : ℂ := q.leadingCoeff with ha_def
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hfz : ∀ z : ℂ, f z = a * z ^ N + c := by
    intro z
    have hev := congrArg (Polynomial.eval z) hfact
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      hq_def, Polynomial.eval_sub] at hev
    rw [hfp z]
    linear_combination -hev
  -- Degree at least two would contradict injectivity via a root of unity.
  have hN1 : N = 1 := by
    by_contra hN1
    have hprim := Complex.isPrimitiveRoot_exp N hN0
    have hζ : f (Complex.exp (2 * Real.pi * Complex.I / N)) = f 1 := by
      rw [hfz, hfz, hprim.pow_eq_one, one_pow]
    exact hprim.ne_one (by omega) (hinj hζ)
  refine ⟨a, c, ha0, funext fun z => ?_⟩
  rw [hfz z, hN1, pow_one]

end RiemannDynamics
