module

public import CutoffError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending a short parabolic time interval

Integrating a Lipschitz speed which decreases from one to zero gives a
nonexpanding clock. The speed is constant on the first half of the
interval. The derivative of a reparametrized solution therefore acquires
a Lipschitz factor, including at the stopping time.
-/

public section
noncomputable section
namespace KAWA.Cutoff
open Set MeasureTheory
open scoped NNReal Topology ENNReal
open DifferentialGeometry.Analysis.Schauder

variable {V : Type*} [NormedAddCommGroup V] {τ α : ℝ≥0}

private theorem exists_clock (hτ : 0 < τ) :
    ∃ σ d : ℝ → ℝ, MapsTo σ (Icc 0 1) (Icc 0 (τ : ℝ)) ∧
      EqOn σ id (Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) ∧
      LipschitzWith 1 σ ∧ (∀ t, HasDerivAt σ (d t) t) ∧
      (∀ t, ‖d t‖ ≤ 1) ∧ ∃ L, LipschitzWith L d := by
  let a := (τ : ℝ)
  have ha : 0 < a := hτ
  let d := fun t : ℝ ↦ min 1 (max 0 ((2/a) * (a - t)))
  let L := (2 : ℝ≥0) / τ
  have hL : LipschitzWith L (fun t : ℝ ↦ (2/a) * (a - t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 2/a), sub_sub_sub_cancel_left, abs_sub_comm t s]
    simp [a, L]
  have hl : LipschitzWith (max 0 (max 0 L)) d :=
    (LipschitzWith.const 1).min ((LipschitzWith.const 0).max hL)
  have hc := hl.continuous
  have hd (t) : 0 ≤ d t := le_min zero_le_one (le_max_left _ _)
  have hb (t) : ‖d t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hd t)]
    exact min_le_left _ _
  let σ := fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, d s
  have hs (t) : HasDerivAt σ (d t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hσ : LipschitzWith 1 σ := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hs t).differentiableAt)
    intro t
    rw [(hs t).deriv]
    exact_mod_cast hb t
  refine ⟨σ, d, ?_, ?_, hσ, hs, hb, _, hl⟩
  · intro t ht
    have hb' (s : ℝ) (hs : 0 ≤ s) : σ s ≤ s := by
      have hh := hσ.dist_le_mul s 0
      have h0 : σ 0 = 0 := by simp [σ]
      rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hs, NNReal.coe_one, one_mul] at hh
      exact (le_abs_self _).trans hh
    refine ⟨intervalIntegral.integral_nonneg ht.1 (fun u _ ↦ hd u), ?_⟩
    rcases le_total t a with h|h
    · exact (hb' t ht.1).trans h
    · have hz : EqOn d (fun _ ↦ 0) (uIcc a t) := by
        rw [uIcc_of_le h]
        intro s hs
        have hm : 2/a * (a - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs.1)
        simp [d, max_eq_left hm]
      have he : σ a = σ t := by
        have hi := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t)
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_const,
          smul_zero, add_zero] at hi
        exact hi
      exact he.symm.le.trans (hb' _ ha.le)
  · intro t ht
    have h : t ≤ a / 2 := by simpa [a] using ht.2
    have hone : EqOn d (fun _ ↦ 1) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      intro s hs
      apply min_eq_left
      apply le_max_of_le_right
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith [hs.2]
    unfold σ
    rw [intervalIntegral.integral_congr hone, intervalIntegral.integral_const]
    simp

/-- Pull back a Hölder field by a nonexpanding change of time. -/
theorem Controlled.retime {F : Type*} [NormedAddCommGroup F] {E : ℝ≥0}
    {Q : Set V} {v : ℝ → V → F} {σ : ℝ → ℝ}
    (hv : Controlled α E (parabolicCylinder (Icc 0 (τ : ℝ)) Q) (fun p ↦ v p.time p.space))
    (hm : MapsTo σ (Icc 0 1) (Icc 0 (τ : ℝ))) (hl : LipschitzWith 1 σ) :
    Controlled α E (parabolicCylinder (Icc 0 1) Q) (fun p ↦ v (σ p.time) p.space) := by
  let c : parabolicCylinder (Icc 0 1) Q → parabolicCylinder (Icc 0 (τ : ℝ)) Q := fun p ↦
    ⟨parabolicPoint (σ p.val.time) p.val.space, hm p.property.1, p.property.2⟩
  constructor
  · intro p hp
    exact hv.1 _ (c ⟨p, hp⟩).property
  · intro p q
    refine hv.2.edist_le_of_le (x := c p) (y := c q) ?_
    change edist (parabolicPoint (σ p.val.time) p.val.space)
      (parabolicPoint (σ q.val.time) q.val.space) ≤ edist p.val q.val
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hpq : dist p.val q.val = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
        (dist p.val.space q.val.space) := by
      simpa only [parabolicPoint_time_space] using
        dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
    rw [dist_parabolicPoint, hpq]
    refine max_le_max (Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)) le_rfl
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl.dist_le_mul p.val.time q.val.time

private theorem clock_factor {d : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L d)
    (ha : α ≤ 1) {Q : Set V} (p q : parabolicCylinder (Icc 0 1) Q) :
    ‖d p.val.time - d q.val.time‖ ≤ (L : ℝ) * dist p q ^ (α : ℝ) := by
  have ht : |p.val.time - q.val.time| ≤ 1 := by
    have hp : p.val.time ∈ Icc (0 : ℝ) 1 := p.property.1
    have hq : q.val.time ∈ Icc (0 : ℝ) 1 := q.property.1
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  rw [← dist_eq_norm]
  apply (hl.dist_le_mul p.val.time q.val.time).trans
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  rw [Real.dist_eq]
  have he : dist p q = max (|p.val.time - q.val.time| ^ (1 / 2 : ℝ))
      (dist p.val.space q.val.space) := by
    rw [Subtype.dist_eq]
    simpa only [parabolicPoint_time_space] using
      dist_parabolicPoint p.val.time q.val.time p.val.space q.val.space
  have ha' : (α : ℝ) ≤ 1 := by exact_mod_cast ha
  rw [he]
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (le_max_left _ _) α.coe_nonneg)
  rw [← Real.rpow_mul (abs_nonneg _)]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht (by positivity : (0 : ℝ) ≤ 1/2 * α)
      (by linarith : 1/2 * (α : ℝ) ≤ 1)

private theorem scaled_retime {d : ℝ → ℝ} {E L : ℝ≥0} (hl : LipschitzWith L d)
    (hb : ∀ t, ‖d t‖ ≤ 1) (ha : α ≤ 1) {Q : Set V} {v : ParabolicPoint V → ℝ}
    (hv : Controlled α E (parabolicCylinder (Icc 0 1) Q) v) :
    Controlled α ((L+1) * E) (parabolicCylinder (Icc 0 1) Q) (fun p ↦ d p.time * v p) := by
  constructor
  · intro p hp
    rw [norm_mul]
    apply (mul_le_mul (hb _) (hv.1 _ hp) (norm_nonneg _) zero_le_one).trans
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left L.coe_nonneg) E.coe_nonneg
  · intro p q
    have hv' := hv.2.dist_le p q
    rw [dist_eq_norm, domRestrict_apply, domRestrict_apply] at hv'
    have hd : ‖d p.val.time * v p.val - d q.val.time * v q.val‖ ≤
        (((L+1) * E : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
      rw [show d p.val.time * v p.val - d q.val.time * v q.val =
        (d p.val.time - d q.val.time) * v p.val + d q.val.time * (v p.val - v q.val) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      apply (add_le_add
        (mul_le_mul (clock_factor hl ha p q) (hv.1 _ p.2) (norm_nonneg _) (by positivity))
        (mul_le_mul (hb _) hv' (norm_nonneg _) zero_le_one)).trans
      push_cast
      exact le_of_eq (by ring)
    rw [edist_dist, edist_dist, dist_eq_norm]
    have he := ENNReal.ofReal_le_ofReal hd
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at he

/-- A short strip extends to the unit strip by composing with a clock.
The constant for the transformed time derivative is fixed before the
field and its bound. The first half of the original strip is unchanged. -/
theorem exists_clock_extension (x : V) (r : ℝ≥0) (hτ : 0 < τ) (_h1 : τ ≤ 1) (ha : α ≤ 1) :
    ∃ σ d : ℝ → ℝ, MapsTo σ (Icc 0 1) (Icc 0 (τ : ℝ)) ∧
      EqOn σ id (Icc 0 (↑(τ/2 : ℝ≥0) : ℝ)) ∧
      LipschitzWith 1 σ ∧ (∀ t, HasDerivAt σ (d t) t) ∧
      ∃ C : ℝ≥0, ∀ E : ℝ≥0, ∀ v : ℝ → V → ℝ,
        Controlled α E (cylinder x r τ) (fun p ↦ v p.time p.space) →
        Controlled α (C*E) (cylinder x r 1) (fun p ↦ d p.time * v (σ p.time) p.space) := by
  obtain ⟨σ, d, hm, he, hl, hd, hb, L, hL⟩ := exists_clock hτ
  refine ⟨σ, d, hm, he, hl, hd, L+1, ?_⟩
  intro E v hv
  have h := scaled_retime hL hb ha (hv.retime hm hl)
  simpa only [cylinder, NNReal.coe_one] using h

end KAWA.Cutoff
