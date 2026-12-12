module

public import LeanWorkspace.KAWA
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

public section

/-! # Negative first Chern class. Uniform convergence for the potentials of given flows

This supplements p. 42. A forward shift and the parabolic maximum principle
control the opposite error to the one given by (5.5). The metric convergence
asserted by Theorem 5.2 is not deduced from the uniform limit of potentials. -/
section

open KAWA Set Filter
open scoped ContDiff Manifold Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem compare_forward_shifts {A B : ℝ} {φ g : ℝ → X → ℝ}
    (hc : ∀ T : ℝ, 0 < T → ContinuousOn (fun p : X × ℝ ↦ φ p.2 p.1) (univ ×ˢ Ico 0 T))
    (hd : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r ↦ φ r x) (g t x - φ t x) t)
    (h0 : ∀ s : ℝ, 0 ≤ s → ∀ x, φ 0 x - φ s x ≤ A)
    (hg : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : X,
      (∀ y : X, φ t y - φ (t+s) y ≤ φ t x - φ (t+s) x) →
      g t x - g (t+s) x ≤ B * Real.exp (-t)) :
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
      φ t x - φ (t+s) x ≤ (A+B*t) * Real.exp (-t) := by
  intro t s ht hs x
  let f := fun p : X × ℝ ↦ Real.exp p.2 * (φ p.2 p.1 - φ (p.2+s) p.1) - B*p.2
  have hT : 0 < t+s+1 := by linarith
  have hfst : ContinuousOn (fun p : X × ℝ ↦ φ p.2 p.1) (univ ×ˢ Icc 0 t) :=
    (hc _ hT).mono (prod_mono_right (fun _ h ↦ ⟨h.1,by linarith [h.2]⟩))
  have hsnd : ContinuousOn (fun p : X × ℝ ↦ φ (p.2+s) p.1) (univ ×ˢ Icc 0 t) :=
    (hc _ hT).comp (f := fun p : X × ℝ ↦ (p.1,p.2+s))
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun p hp ↦ ⟨mem_univ _,add_nonneg hp.2.1 hs,by
        change p.2+s < t+s+1
        linarith [hp.2.2]⟩)
  have hfc : ContinuousOn f (univ ×ˢ Icc 0 t) :=
    (continuousOn_snd.rexp.mul (hfst.sub hsnd)).sub (continuousOn_const.mul continuousOn_snd)
  have hi (z : X) : f (z,0) ≤ A := by simpa [f] using h0 s hs z
  have hmax (r : ℝ) (hr : r ∈ Ioc 0 t) (z : X) (hm : ∀ y, f (y,r) ≤ f (z,r)) :
      ∃ d : ℝ, HasDerivWithinAt (fun p ↦ f (z,p)) d (Iio r) r ∧ d ≤ 0 := by
    have hbound := hg s r hs hr.1.le z (by
      intro y
      exact (mul_le_mul_iff_right₀ (Real.exp_pos r)).mp
        ((sub_le_sub_iff_right (B*r)).mp (hm y)))
    have he := (hd _ (add_pos_of_pos_of_nonneg hr.1 hs) z).scomp r
      ((hasDerivAt_id' r).add_const s)
    have hder := ((Real.hasDerivAt_exp r).fun_mul ((hd _ hr.1 z).fun_sub he)).fun_sub
      ((hasDerivAt_id' r).const_mul B)
    refine ⟨_,hder.hasDerivWithinAt,?_⟩
    have h := mul_le_mul_of_nonneg_left hbound (Real.exp_pos r).le
    rw [mul_left_comm (Real.exp r) B,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at h
    simp only [Function.comp_apply,smul_eq_mul]
    linarith only [h]
  have h := parabolic_maximum hfc hi hmax x (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos t),mul_comm]
  exact sub_le_iff_le_add.mp h

omit [TopologicalSpace X] [CompactSpace X] in
private theorem uniform_of_shift_estimates {A B : ℝ} {φ : ℝ → X → ℝ} {L : X → ℝ}
    (hl : ∀ x, Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x)))
    (hup : ∀ t : ℝ, 0 ≤ t → ∀ x, L x ≤ φ t x + A*(2+t)*Real.exp (-t))
    (hshift : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
      φ t x - φ (t+s) x ≤ (3*A+B*t) * Real.exp (-t)) :
    TendstoUniformly φ L atTop := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hu : Tendsto (fun t ↦ A*(2+t)*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,mul_assoc,add_mul] using ((h1.const_mul 2).add h2).const_mul A
  have hv : Tendsto (fun t ↦ (3*A+B*t)*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,mul_assoc,add_mul] using (h1.const_mul (3*A)).add (h2.const_mul B)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ),hu.eventually (gt_mem_nhds hε),
    hv.eventually (gt_mem_nhds hε)] with t ht hte hte' x
  have hlim := (hl x).comp (tendsto_atTop_add_const_left _ t tendsto_id)
  have h := le_of_tendsto (hlim.const_sub (φ t x))
    ((eventually_ge_atTop (0:ℝ)).mono fun s hs ↦ hshift t s ht hs x)
  rw [Real.dist_eq, abs_lt]
  change A * (2+t) * Real.exp (-t) < ε at hte
  change (3*A+B*t) * Real.exp (-t) < ε at hte'
  constructor <;> linarith only [h, hte,hte',hup t ht x]

assert_no_sorry compare_forward_shifts
#print axioms compare_forward_shifts
assert_no_sorry uniform_of_shift_estimates
#print axioms uniform_of_shift_estimates
end

section

namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {w₀ χ : ↥(closedForms n X)}

/-- The zero barrier for a Kähler representative of the limiting class gives
a uniform lower metric bound, stated in the matrix order in every chart. -/
private theorem negative_volume_comparison (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, IsNormalizedFlow w₀ w → ∀ t : ℝ, 0 ≤ t →
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        metricMatrix w₀ e z ≤ C • metricMatrix (w t) e z := by
  obtain ⟨r,hr,hp⟩ := negative_background_time hη w₀
  have hbar (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target)
      (_ : 0 < (fun _ : X ↦ (1 : ℝ)) (e.val.symm z)) :
      (-r) • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ (fun _ : X ↦ (1 : ℝ))) ∘ e.val.symm)) z) := by
    have h := (metricMatrix_posDef hp e hz).posSemidef.nonneg
    rw [metricMatrix_add,metricMatrix_smul] at h
    have he : leviMatrix (fderiv ℝ (fderiv ℝ
        ((Real.log ∘ (fun _ : X ↦ (1 : ℝ))) ∘ e.val.symm)) z) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      apply Complex.ext <;> simp [Function.comp_def, leviMatrix, leviValue]
    rw [he, add_zero, ← sub_nonneg, neg_smul, sub_neg_eq_add]
    exact h
  obtain ⟨C,hC,H⟩ := normalized_weight_metric_on_compact (u := fun _ ↦ 1)
    h₀ Ω hχ continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun _ _ ↦ contMDiffAt_const) (neg_pos.mpr hr) hbar isCompact_univ
    (fun _ _ ↦ show (0 : ℝ) < 1 from one_pos)
  refine ⟨C+1, add_pos hC one_pos, ?_⟩
  intro w hw t ht e z hz
  have hk : IsKahler (w t) := (hw (t+1) (ht.trans_lt (lt_add_one t))).2.2.choose t
    ⟨ht,lt_add_one t⟩
  have hpos : IsKahler ((C+1) • w t - w₀) := by
    intro f y hy v hv
    have h := (inv_mul_le_iff₀ hC).mp (H w hw t ht f y hy (mem_univ _) v).1
    change 0 < (C+1) * (w t).val f y ![v, Complex.I • v] - w₀.val f y ![v, Complex.I • v]
    linarith only [h, hk f y hy v hv]
  have he := metricMatrix_add ((C+1) • w t - w₀) w₀ e z
  rw [show (C+1) • w t - w₀ + w₀ = (C+1) • w t by module, metricMatrix_smul] at he
  rw [he]
  exact le_add_of_nonneg_left (metricMatrix_posDef hpos e hz).posSemidef.nonneg

/-- The time shift s can be arbitrarily large. Only the earlier time t
occurs in the upper bound at a spatial maximum of the potential difference. -/
private theorem negative_time_shift_at_max (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : X,
        (∀ y : X, φ t y - φ (t+s) y ≤ φ t x - φ (t+s) x) →
        kahlerLog (w t) Ω x - kahlerLog (w (t+s)) Ω x ≤ B * Real.exp (-t) := by
  obtain ⟨C,hC,hcomp⟩ := negative_volume_comparison h₀ hη Ω hχ
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine ⟨n * C + 1, add_pos_of_nonneg_of_pos (mul_nonneg hn hC.le) one_pos, ?_⟩
  intro w φ hi H s t hs ht x hm
  have hw : IsNormalizedFlow w₀ w := (normalized_iff_potential Ω hχ).mpr ⟨φ,hi,H⟩
  have ht' := add_nonneg ht hs
  have hT := ht'.trans_lt (lt_add_one (t+s))
  obtain ⟨ha,hp,_⟩ := (H _ hT).2 t ⟨ht,(le_add_of_nonneg_right hs).trans_lt (lt_add_one _)⟩
  obtain ⟨hb,hq,_⟩ := (H _ hT).2 (t+s) ⟨ht',lt_add_one _⟩
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hmax : IsLocalMax (⇑(φ t - φ (t+s))) x := Eventually.of_forall hm
  have hdiff : metricMatrix (ddC n X (φ t - φ (t+s))) e (e.val x) ≤ 0 := by
    rw [metricMatrix_ddC _ e hz]
    exact (smooth_maximum (φ t - φ (t+s)).contMDiff hmax).1
  have hH : metricMatrix (ddC n X (φ t)) e (e.val x) ≤
      metricMatrix (ddC n X (φ (t+s))) e (e.val x) := by
    have hh := metricMatrix_add (ddC n X (φ t - φ (t+s))) (ddC n X (φ (t+s))) e (e.val x)
    rw [← map_add, sub_add_cancel] at hh
    rw [hh]
    exact add_le_of_nonpos_left hdiff
  have htime : 0 ≤ Real.exp (-t) - Real.exp (-(t+s)) := by
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right hs)))
  have haux : metricMatrix (w t) e (e.val x) ≤ metricMatrix (w (t+s)) e (e.val x) +
      Real.exp (-t) • metricMatrix w₀ e (e.val x) := by
    have hA := smul_nonneg (Real.exp_pos (-(t+s))).le
      (metricMatrix_posDef h₀ e hz).posSemidef.nonneg
    have hB := smul_nonneg htime (metricMatrix_posDef hη e hz).posSemidef.nonneg
    rw [← sub_nonneg, ha, hb]
    simp only [metricMatrix_add, metricMatrix_smul]
    convert add_nonneg (add_nonneg hA hB) (sub_nonneg.mpr hH) using 1
    module
  have hd : 0 < 1 + C * Real.exp (-t) := add_pos one_pos (mul_pos hC (Real.exp_pos _))
  have hord : metricMatrix (w t) e (e.val x) ≤
      metricMatrix ((1 + C * Real.exp (-t)) • w (t+s)) e (e.val x) := by
    rw [metricMatrix_smul, add_smul, one_smul, mul_comm C, mul_smul]
    exact haux.trans (add_le_add_right (smul_le_smul_of_nonneg_left
      (hcomp w hw _ ht' e _ hz) (Real.exp_pos _).le) _)
  have hlog : kahlerLog (w t) Ω x ≤ kahlerLog ((1 + C * Real.exp (-t)) • w (t+s)) Ω x := by
    have hdet := det_le_det_of_posDef (metricMatrix_posDef hp e hz) hord
    have hΩ := Ω.positive e _ hz
    exact Real.log_le_log (div_pos (mul_pos (factorial_pos_real n)
      (metricMatrix_det_pos hp e hz)) hΩ)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Complex.le_def.mp hdet).1 (factorial_pos_real n).le) hΩ.le)
  rw [kahlerLog_smul hq hd] at hlog
  linarith only [hlog,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd) hn,
    Real.exp_pos (-t)]

example (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : X,
        (∀ y : X, φ t y - φ (t+s) y ≤ φ t x - φ (t+s) x) →
        kahlerLog (w t) Ω x - kahlerLog (w (t+s)) Ω x ≤ B * Real.exp (-t) :=
  negative_time_shift_at_max h₀ hη Ω hχ

assert_no_sorry negative_volume_comparison
assert_no_sorry negative_time_shift_at_max
#print axioms negative_volume_comparison
#print axioms negative_time_shift_at_max

end KAWA
end


/-! # KAWA Theorem 5.2, estimates for given long-time solutions

The universal potential limit concerns a common choice of volume form Ω
and representative χ. These tests do not assert existence of a long-time
flow, smooth convergence, or existence of an Einstein metric.
-/

namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The positive background representative and its prescribed Ricci volume. -/
private theorem negative_class_background (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X), IsKahler χ ∧
      classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ ∧ ricciVolume Ω = -χ := by
  have hc := (kahlerCone n X).smul_mem (mul_pos zero_lt_two Real.pi_pos) hneg
  rw [smul_neg, ← neg_smul] at hc
  obtain ⟨χ,hχ,he⟩ := hc
  obtain ⟨F,_,hF⟩ := prescribed_ricci_volume h₀ χ he (kahlerVolume w₀ h₀)
  exact ⟨χ,scaleVolume _ F,hχ,he,hF⟩

/-- The identically zero barrier works globally, without any exceptional set. -/
private theorem negative_class_zero_barrier {χ : ↥(closedForms n X)}
    (hχ : IsKahler χ) (a₀ : ↥(closedForms n X)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (e : Chart n X) z, z ∈ e.val.target → (0 : WithBot ℝ) ≠ ⊥ →
      ε • metricMatrix a₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun _ : X ↦ (0 : WithBot ℝ).unbotD 0) ∘ e.val.symm)) z) := by
  obtain ⟨r,hr,hpos⟩ := negative_background_time hχ a₀
  refine ⟨-r,neg_pos.mpr hr,?_⟩
  intro e z hz _
  have h := (metricMatrix_posDef hpos e hz).posSemidef.nonneg
  rw [metricMatrix_add,metricMatrix_smul] at h
  have hzero : leviMatrix (fderiv ℝ (fderiv ℝ
      ((fun _ : X ↦ (0 : WithBot ℝ).unbotD 0) ∘ e.val.symm)) z) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    apply Complex.ext <;> simp [leviMatrix,leviValue,Function.comp_def]
  rw [hzero,add_zero,← sub_nonneg,neg_smul,sub_neg_eq_add]
  exact h

/-- Fixing χ and Ω gives one limit for every initial form and every
solution of (5.3). If no solution exists, the assertion is universal. -/
private theorem negative_class_common_limit {χ : ↥(closedForms n X)}
    (hχ : IsKahler χ) (Ω : PositiveVolume n X) (he : ricciVolume Ω = -χ) :
    ∃ L : X → ℝ, UpperSemicontinuous L ∧
      ∀ (a₀ : ↥(closedForms n X)), IsKahler a₀ →
      ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • a₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ x : X, Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x)) := by
  by_cases h : ∃ (b₀ : ↥(closedForms n X)) (b : ℝ → ↥(closedForms n X)),
      IsKahler b₀ ∧ IsNormalizedFlow b₀ b
  · obtain ⟨b₀,b,hb₀,hb⟩ := h
    obtain ⟨ξ,hj,G⟩ := (normalized_iff_potential Ω he).mp hb
    obtain ⟨ε,hε,hbar⟩ := negative_class_zero_barrier hχ b₀
    let ψ : X → WithBot ℝ := fun _ ↦ 0
    have hc : UpperSemicontinuous ψ := continuous_const.upperSemicontinuous
    have hs (x : X) (_ : ψ x ≠ ⊥) : ContinuousAt ψ x ∧
        ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x :=
      ⟨continuousAt_const,contMDiffAt_const⟩
    obtain ⟨_,_,hlim⟩ := normalized_limit_on_regular hb₀ Ω he ψ hc (fun _ ↦ le_rfl) hs hε hbar
    obtain ⟨L,hL,hξ⟩ := hlim b ξ hj G
    let i : X → {x : X // ψ x ≠ ⊥} := fun x ↦ ⟨x,WithBot.zero_ne_bot⟩
    have hi : Continuous i := continuous_id.subtype_mk _
    refine ⟨L ∘ i,hL.comp hi,?_⟩
    intro a₀ ha₀ w φ h0 H x
    obtain ⟨M,_,hM⟩ := normalized_limit_independent hb₀ ha₀ Ω he ψ hc (fun _ ↦ le_rfl)
      hs hε hbar hj G h0 H
    have hx : M (i x) = L (i x) := tendsto_nhds_unique (hM (i x)).1 (hξ (i x)).1
    rw [Function.comp_apply,← hx]
    exact (hM (i x)).2
  · refine ⟨fun _ ↦ 0,continuous_const.upperSemicontinuous,?_⟩
    intro a₀ ha₀ w φ h0 H
    exact (h ⟨a₀,w,ha₀,(normalized_iff_potential Ω he).mpr ⟨φ,h0,H⟩⟩).elim

/-- Two-sided comparison on all of X, including the initial time. -/
private theorem negative_class_metric {χ : ↥(closedForms n X)}
    (hχ : IsKahler χ) (Ω : PositiveVolume n X) (he : ricciVolume Ω = -χ)
    {a₀ : ↥(closedForms n X)} (ha₀ : IsKahler a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow a₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
        C⁻¹ * a₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
        (w t).val e z ![v, Complex.I • v] ≤ C * a₀.val e z ![v, Complex.I • v] := by
  obtain ⟨ε,hε,hbar⟩ := negative_class_zero_barrier hχ a₀
  obtain ⟨C,hC,h⟩ := normalized_metric_on_compact ha₀ Ω he (fun _ ↦ (0 : WithBot ℝ))
    continuous_const.upperSemicontinuous (fun _ ↦ le_rfl)
    (fun _ _ ↦ ⟨continuousAt_const,contMDiffAt_const⟩)
    hε hbar isCompact_univ (fun _ _ ↦ WithBot.zero_ne_bot)
  exact ⟨C,hC,fun w hw t ht e z hz ↦ h w hw t ht e z hz (mem_univ _)⟩

/-- Global consequences of the hypothesis of KAWA Theorem 5.2. The common
limit is chosen before all initial metrics, the comparison constant after
the initial metric and before all solutions, times, charts and vectors. -/
theorem negative_class_potentials (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (L : X → ℝ),
      IsKahler χ ∧ classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ ∧
      ricciVolume Ω = -χ ∧ UpperSemicontinuous L ∧
      ∀ (a₀ : ↥(closedForms n X)), IsKahler a₀ →
        (∀ t : ℝ, 0 ≤ t → IsKahler (Real.exp (-t) • a₀ + (1 - Real.exp (-t)) • χ)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow a₀ w →
          (∀ t : ℝ, 0 ≤ t → ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
            C⁻¹ * a₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
            (w t).val e z ![v, Complex.I • v] ≤ C * a₀.val e z ![v, Complex.I • v]) ∧
          ∃ φ : ℝ → FunR, φ 0 = 0 ∧
            (∀ T : ℝ, 0 < T →
              SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
              ∀ t ∈ Ico 0 T,
                w t = Real.exp (-t) • a₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
                IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
                  (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) ∧
            ∀ x : X, Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x)) := by
  obtain ⟨χ,Ω,hχ,hclass,he⟩ := negative_class_background h₀ hneg
  obtain ⟨L,hL,hlim⟩ := negative_class_common_limit hχ Ω he
  refine ⟨χ,Ω,L,hχ,hclass,he,hL,?_⟩
  intro a₀ ha₀
  obtain ⟨C,hC,hmet⟩ := negative_class_metric hχ Ω he ha₀
  refine ⟨fun t ht ↦ ha₀.convex hχ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),C,hC,?_⟩
  intro w hw
  obtain ⟨φ,h0,H⟩ := (normalized_iff_potential Ω he).mp hw
  exact ⟨hmet w hw,φ,h0,H,hlim a₀ ha₀ w φ h0 H⟩

assert_no_sorry negative_class_background
assert_no_sorry negative_class_zero_barrier
assert_no_sorry negative_class_common_limit
assert_no_sorry negative_class_metric
assert_no_sorry negative_class_potentials
#print axioms negative_class_background
#print axioms negative_class_zero_barrier
#print axioms negative_class_common_limit
#print axioms negative_class_metric
#print axioms negative_class_potentials

/-- For the positive background, the normalized potentials of every solution
converge uniformly, with a two-sided error bound independent of the solution. -/
theorem negative_uniform_convergence {χ : ↥(closedForms n X)}
    (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∃ L : X → ℝ, Continuous L ∧ TendstoUniformly (fun t x ↦ φ t x) L atTop ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : X,
          -(A * (2+t) * Real.exp (-t)) ≤ φ t x - L x ∧
          φ t x - L x ≤ (3*A+B*t) * Real.exp (-t) := by
  obtain ⟨ε,hε,hbar⟩ := negative_class_zero_barrier hη w₀
  obtain ⟨A,hA,ha⟩ := normalized_limit_on_regular h₀ Ω hχ
    (fun _ ↦ (0 : WithBot ℝ)) continuous_const.upperSemicontinuous (fun _ ↦ le_rfl)
    (fun _ _ ↦ ⟨continuousAt_const,contMDiffAt_const⟩) hε hbar
  obtain ⟨B,hB,hb⟩ := KAWA.negative_time_shift_at_max h₀ hη Ω hχ
  refine ⟨A,B,hA,hB,?_⟩
  intro w φ hi H
  obtain ⟨l,_,hl⟩ := ha w φ hi H
  let L := fun x : X ↦ l ⟨x,WithBot.zero_ne_bot⟩
  have htend (x : X) : Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x)) :=
    (hl ⟨x,WithBot.zero_ne_bot⟩).1
  have hup (t : ℝ) (ht : 0 ≤ t) (x : X) : L x ≤ φ t x + A * (2+t) * Real.exp (-t) :=
    (hl ⟨x,WithBot.zero_ne_bot⟩).2.2.2.1 t ht
  have h0 (s : ℝ) (hs : 0 ≤ s) (x : X) : φ 0 x - φ s x ≤ 3 * A := by
    have hlo : -A ≤ L x := by
      simpa only [WithBot.unbotD_zero,zero_sub] using (hl ⟨x,WithBot.zero_ne_bot⟩).2.1
    have hle : (2+s) * Real.exp (-s) ≤ 2 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [hs, Real.add_one_le_exp s]
    rw [hi,show (0 : FunR) x = 0 from rfl]
    linarith only [hlo, hup s hs x, mul_le_mul_of_nonneg_left hle hA.le]
  have hd (t : ℝ) (ht : 0 < t) (x : X) : HasDerivAt (fun s ↦ φ s x)
      (kahlerLog (w t) Ω x - φ t x) t :=
    ((((H _ (add_pos ht one_pos)).2 t ⟨ht.le,lt_add_one _⟩).2.2 x).hasDerivAt
      (Ico_mem_nhds ht (lt_add_one _)))
  have hshift := compare_forward_shifts (φ := fun t x ↦ φ t x)
    (g := fun t x ↦ kahlerLog (w t) Ω x) (fun T hT ↦ (H T hT).1.continuousOn)
    hd h0 (hb w φ hi H)
  have huni := uniform_of_shift_estimates htend hup hshift
  refine ⟨L,huni.continuous (Eventually.of_forall fun t ↦ (φ t).contMDiff.continuous).frequently,
    huni,?_⟩
  intro t ht x
  refine ⟨by linarith only [hup t ht x],?_⟩
  have hlim := (htend x).comp (tendsto_atTop_add_const_left _ t tendsto_id)
  exact le_of_tendsto (hlim.const_sub (φ t x))
    ((eventually_ge_atTop (0:ℝ)).mono fun s hs ↦ hshift t s ht hs x)

assert_no_sorry negative_uniform_convergence
#print axioms negative_uniform_convergence

private theorem negative_smul_comp {A B : Type*} [TopologicalSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {K : Set A} (hK : IsCompact K) {f : A → B} (hf : ContinuousOn f K)
    {g : ℝ → A → B} (hg : TendstoUniformlyOn g f atTop K)
    {u c : ℝ → ℝ} (hu : Tendsto u atTop atTop) (hc : Tendsto c atTop (𝓝 1)) :
    TendstoUniformlyOn (fun t x ↦ c t • g (u t) x) f atTop K := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf
  have hsmall : Tendsto (fun t ↦ ‖1 - c t‖ * M) atTop (𝓝 0) := by
    simpa using ((hc.const_sub 1).norm.mul_const M)
  have hbounded : ∀ᶠ t in atTop, ‖c t‖ < 2 :=
    hc.norm.eventually_lt_const (by simp)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hclose := hu.eventually (Metric.tendstoUniformlyOn_iff.mp hg (ε / 4) (by positivity))
  filter_upwards [hbounded, hsmall.eventually_lt_const (half_pos hε), hclose] with t ht h₁ h₂
  intro x hx
  calc
    dist (f x) (c t • g (u t) x) ≤
        dist (f x) (c t • f x) + dist (c t • f x) (c t • g (u t) x) := dist_triangle _ _ _
    _ = ‖1 - c t‖ * ‖f x‖ + ‖c t‖ * dist (f x) (g (u t) x) := by
      simp only [dist_eq_norm, ← norm_smul, sub_smul, one_smul, smul_sub]
    _ ≤ ‖1 - c t‖ * M + 2 * dist (f x) (g (u t) x) :=
      add_le_add (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ht.le dist_nonneg)
    _ < ε := by linarith only [h₁, h₂ x hx]

/-- A common continuous potential for all given long-time solutions, in
the original rescaling of Theorem 5.2. This does not assert long-time existence. -/
theorem negative_uniform_rescaled (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (L : X → ℝ),
      IsKahler χ ∧ classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ ∧
      ricciVolume Ω = -χ ∧ Continuous L ∧
      ∀ (a₀ : ↥(closedForms n X)), IsKahler a₀ →
      ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn a₀ w ⊤ →
      ∃ Φ : ℝ → FunR,
        (∀ s : ℝ, 0 < s → s⁻¹ • w s = s⁻¹ • a₀ + χ + ddC n X (Φ s)) ∧
        TendstoUniformly (fun s x ↦ Φ s x) L atTop := by
  obtain ⟨χ,Ω,L,hχ,hclass,he,_,h⟩ := negative_class_potentials h₀ hneg
  have hcon (a₀ : ↥(closedForms n X)) (ha₀ : IsKahler a₀)
      (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR) (hi : φ 0 = 0)
      (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • a₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
      (hl : ∀ x : X, Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x))) :
      Continuous L ∧ TendstoUniformly (fun t x ↦ φ t x) L atTop := by
    obtain ⟨_,_,_,_,hc⟩ := negative_uniform_convergence ha₀ hχ Ω he
    obtain ⟨M,hM,hu,_⟩ := hc w φ hi H
    have heq : L = M := funext fun x ↦ tendsto_nhds_unique (hl x) (hu.tendsto_at x)
    rw [heq]
    exact ⟨hM,hu⟩
  by_cases hL : Continuous L
  case neg =>
    refine ⟨χ,Ω,fun _ ↦ 0,hχ,hclass,he,continuous_const,?_⟩
    intro a₀ ha₀ w hw
    obtain ⟨_,_,hflow⟩ := (h a₀ ha₀).2
    obtain ⟨_,φ,hi,H,hlim⟩ := hflow _ (normalize_isFlow hw)
    exact (hL (hcon a₀ ha₀ _ φ hi H hlim).1).elim
  refine ⟨χ,Ω,L,hχ,hclass,he,hL,?_⟩
  intro a₀ ha₀ w hw
  obtain ⟨_,_,hflow⟩ := (h a₀ ha₀).2
  obtain ⟨_,φ,hi,H,hlim⟩ := hflow _ (normalize_isFlow hw)
  refine ⟨fun s ↦ (s⁻¹ + 1) • φ (Real.log (1+s)),?_,?_⟩
  · intro s hs
    have h1 := add_pos one_pos hs
    let t := Real.log (1+s)
    have ht : 0 < t := Real.log_pos (lt_add_of_pos_right 1 hs)
    have hform := ((H (t+1) (ht.trans (lt_add_one t))).2 t ⟨ht.le,lt_add_one t⟩).1
    have hm : (s⁻¹+1) * Real.exp (-t) = s⁻¹ := by
      rw [Real.exp_neg,Real.exp_log h1,← div_eq_mul_inv,div_eq_iff h1.ne',mul_add,mul_one,
        inv_mul_cancel₀ hs.ne']
    have hc : (s⁻¹+1) * (1-Real.exp (-t)) = 1 := by
      rw [mul_sub,mul_one,hm,add_sub_cancel_left]
    have hnorm : (s⁻¹+1) • normalizeFlow w t = s⁻¹ • w s := by
      rw [normalizeFlow,smul_smul,hm,Real.exp_log h1,add_sub_cancel_left]
    rw [← hnorm,hform,smul_add,smul_add,smul_smul,smul_smul,hm,hc,one_smul,map_smul]
  · have htime : Tendsto (fun s : ℝ ↦ Real.log (1+s)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
        tendsto_id)
    have hfac : Tendsto (fun s : ℝ ↦ s⁻¹+1) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const 1
    have huni := (hcon a₀ ha₀ _ φ hi H hlim).2
    exact tendstoUniformlyOn_univ.mp (negative_smul_comp isCompact_univ hL.continuousOn
      (tendstoUniformlyOn_univ.mpr huni) htime hfac)

assert_no_sorry negative_smul_comp
#print axioms negative_smul_comp
assert_no_sorry negative_uniform_rescaled
#print axioms negative_uniform_rescaled

end KAWA
