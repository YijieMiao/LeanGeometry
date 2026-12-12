module

public import KAWANegative
public import KawaQin.TopPower
import all LeanWorkspace.KAWA.UniformComparison
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The negative-class case of the mass limit on p. 42

The second heat barrier has a reversed sign for S so negative that
−(ω₀ + Sχ) is Kähler. This gives an integrable lower bound for the
normalized speed in addition to (5.5), without assuming metric convergence.
-/

public section
namespace KAWA
open Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem negative_time_for_speed (hη : IsKahler χ) (w₀ : ↥(closedForms n X)) :
    ∃ S : ℝ, S < -1 ∧ IsKahler (-(w₀ + S • χ)) := by
  obtain ⟨r,hr,hp⟩ := negative_background_time hη w₀
  have hr' := inv_lt_zero.mpr hr
  refine ⟨r⁻¹ - 1, by linarith, ?_⟩
  have he : -(w₀ + (r⁻¹ - 1) • χ) = (-r⁻¹) • (χ + r • w₀) + χ := by
    rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hr.ne]
    module
  rw [he]
  exact (hp.smul (neg_pos.mpr hr')).add hη

private theorem negative_speed_barrier (S : ℝ) (hB : IsKahler (-(w₀ + S • χ)))
    (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 < T →
      ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t ∈ Ico 0 T, ∀ x : X, (S-t) * kahlerLog (w t) Ω x +
        flowPotential hw.1 hw.2.2.choose Ω t x + (n : ℝ) * t ≤ M := by
  have hc : Continuous (fun x ↦ S * kahlerLog w₀ Ω x) := by
    rw [kahlerLog_eq h₀ Ω]
    exact continuous_const.mul (volumeLogRatio (kahlerVolume w₀ h₀) Ω).contMDiff.continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro T hT w hw t ht x
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  let F := fun p : X × ℝ ↦ (S-p.2) * kahlerLog (w p.2) Ω p.1 + φ p.2 p.1 + (n : ℝ) * p.2
  have hcont : ContinuousOn F (univ ×ˢ Ico 0 T) :=
    ((((continuous_const (y := S)).sub continuous_snd).continuousOn.mul
      (hw.1.continuousOn_kahlerLog hw.2.2.choose Ω)).add
        (flowPotential_continuous hw.1 hw.2.2.choose Ω)).add
          ((continuous_const (y := (n : ℝ))).mul continuous_snd).continuousOn
  have hi (y : X) : F (y,0) ≤ max M 0 := by
    have hzero : φ 0 y = 0 := by
      unfold φ
      rw [flowPotential_zero hw.1 hw.2.2.choose Ω hT]
      rfl
    simp only [F, sub_zero, hw.2.1, hzero, add_zero, mul_zero]
    exact (le_abs_self _).trans ((hM y (mem_univ y)).trans (le_max_left _ _))
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine parabolic_maximum (f := F) (hcont.mono (prod_mono_right hsub)) hi ?_ x
    (show t ∈ Icc 0 t from ⟨ht.1,le_rfl⟩)
  intro s hs y hm
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hu : s ∈ Ico 0 T := ⟨hs.1.le,hs'.2⟩
  have hp := hw.2.2.choose s hu
  let ψ := volumeLogRatio (kahlerVolume (w s) hp) Ω
  have hmax : IsLocalMax (⇑((S-s) • ψ + φ s)) y := by
    refine Eventually.of_forall fun z ↦ ?_
    change (S-s) * ψ z + φ s z ≤ (S-s) * ψ y + φ s y
    have h := hm z
    simp only [F,kahlerLog_eq hp Ω,add_le_add_iff_right] at h
    exact h
  have hL := (complexLaplacian_maximum hp ((S-s) • ψ + φ s) hmax).2
  have he := heat_second hp (φ s) s (hw.potential_form Ω hχ hu) Ω hχ S y
  have htr := metricTrace_nonneg hp hB y
  rw [map_neg (metricTrace hp) (w₀ + S • χ)] at htr
  change 0 ≤ -metricTrace hp (w₀ + S • χ) y at htr
  refine ⟨_, (uniform_test_derivative hw Ω S hs' hp y).hasDerivWithinAt, ?_⟩
  exact (sub_nonpos.mp (he.symm ▸ neg_nonneg.mp htr)).trans hL

private theorem negative_speed_bound {M S A d p t : ℝ}
    (hM : 0 ≤ M) (hS : S < -1) (hA : 0 < A) (hp : p ≤ A) (ht : 0 ≤ t)
    (h : -(Real.exp t - 1 - S) * d ≤ M - (1+S) * (p + n*t)) :
    -((M + (-(1+S)) * (A+n*t)) * Real.exp (-t)) ≤ d := by
  have hc : 0 < -(1+S) := by linarith
  have hu := mul_le_mul_of_nonneg_left (add_le_add_left hp ((n:ℝ)*t)) hc.le
  rw [neg_le,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos t)]
  rcases le_total d 0 with hd | hd
  · linarith only [h,hu,mul_nonneg hc.le (neg_nonneg.mpr hd)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Real.exp_pos t).le).trans
      (add_nonneg hM (mul_nonneg hc.le
        (add_nonneg hA.le (mul_nonneg (Nat.cast_nonneg _) ht))))

/-- A uniform lower bound decaying to zero, for any normalized potential
with Kähler reference χ in the limiting class. -/
theorem negative_normalized_speed_lower (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧
      ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X,
        -((A + B*t) * Real.exp (-t)) ≤ kahlerLog (w t) Ω x - φ t x := by
  obtain ⟨S,hS,hB⟩ := negative_time_for_speed hη w₀
  obtain ⟨M,hM,hm⟩ := negative_speed_barrier S hB h₀ Ω hχ
  obtain ⟨A,hA,ha⟩ := normalized_potential_upper w₀ χ Ω h₀
  have hc : 0 < -(1+S) := by linarith
  refine ⟨M + (-(1+S))*A, (-(1+S))*n, add_pos_of_nonneg_of_pos hM (mul_pos hc hA),
    mul_nonneg hc.le (Nat.cast_nonneg _),?_⟩
  intro w φ hi H t ht x
  have hw := (normalized_iff_potential (w₀ := w₀) (w := w) Ω hχ).mpr ⟨φ,hi,H⟩
  have hd := fun U hU s hs ↦ ((H U hU).2 s hs).2.2
  have he := Real.exp_pos t
  have hs : Real.exp t - 1 ∈ Ico 0 (Real.exp t) :=
    ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht),sub_lt_self _ one_pos⟩
  have h := denormalize_isFlow hw _ he le_top
  have htest := hm _ he _ h _ hs x
  have hv := denormalized_value hw Ω hi hd he hs x
  dsimp only at hv
  rw [hv] at htest
  have hp := (hw (t+1) (ht.trans_lt (lt_add_one _))).2.2.choose t ⟨ht,lt_add_one t⟩
  have hlog : kahlerLog (denormalizeFlow w (Real.exp t - 1)) Ω x =
      kahlerLog (w t) Ω x + n * t := by
    rw [denormalizeFlow,add_sub_cancel,Real.log_exp,kahlerLog_smul hp he,Real.log_exp]
  rw [hlog,add_sub_cancel,Real.log_exp] at htest
  rw [add_assoc,mul_assoc (-(1+S)),← mul_add]
  apply negative_speed_bound hM hS hA (ha w φ hi H t ht x) ht
  linarith only [htest]

private theorem negative_speed_eq (Ω : PositiveVolume n X) {φ : ℝ → FunR}
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    (t : ℝ) (ht : 0 < t) (x : X) :
    deriv (fun s ↦ φ s x) t = kahlerLog (w t) Ω x - φ t x :=
  ((((H _ (add_pos ht one_pos)).2 t ⟨ht.le,lt_add_one _⟩).2.2 x).hasDerivAt
    (Ico_mem_nhds ht (lt_add_one _))).deriv

/-- The time derivative of every normalized potential tends uniformly to zero. -/
theorem negative_normalized_speed_tendsto (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) :
    TendstoUniformly (fun t x ↦ deriv (fun s ↦ φ s x) t) (fun _ ↦ 0) atTop := by
  obtain ⟨A,B,_,_,hl⟩ := negative_normalized_speed_lower h₀ hη Ω hχ
  obtain ⟨C,_,hu⟩ := normalized_speed_upper h₀ Ω hχ
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero
  have h₂ : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₃ : Tendsto (fun t : ℝ ↦ (A+B*t)*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,mul_assoc,add_mul] using (h₁.const_mul A).add (h₂.const_mul B)
  have h₄ : Tendsto (fun t : ℝ ↦ C*(1+t)*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,mul_assoc,add_mul,one_mul] using (h₁.add h₂).const_mul C
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), h₃.eventually (gt_mem_nhds hε),
    h₄.eventually (gt_mem_nhds hε)] with t ht ha hc x
  have hT := add_pos ht one_pos
  have ht' : t ∈ Ico 0 (t+1) := ⟨ht.le,lt_add_one _⟩
  have hup := hu w φ hi H _ hT t ht' x
  rw [(((H _ hT).2 t ht').2.2 x).derivWithin (uniqueDiffOn_Ico _ _ t ht')] at hup
  rw [negative_speed_eq Ω H t ht x,dist_zero_left,Real.norm_eq_abs,abs_lt]
  exact ⟨(neg_lt_neg ha).trans_le (hl w φ hi H t ht.le x),hup.trans_lt hc⟩

omit [T2Space X] in
private theorem exp_uniform_limit {F : ℝ → X → ℝ} {L : X → ℝ} (hL : Continuous L)
    (h : TendstoUniformly F L atTop) :
    TendstoUniformly (fun t x ↦ Real.exp (F t x)) (fun x ↦ Real.exp (L x)) atTop := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  have hB (x : X) : |L x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x (mem_univ _)
  have hc : UniformContinuousOn Real.exp (Icc (-(C+1)) (C+1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  refine hc.comp_tendstoUniformly_eventually ?_ ?_ h
  · filter_upwards [Metric.tendstoUniformly_iff.mp h 1 one_pos] with t ht x
    have hd := ht x
    rw [Real.dist_eq,abs_lt] at hd
    exact abs_le.mp (by rw [abs_le]; constructor <;> linarith only [hd,abs_le.mp (hB x)])
  · exact fun x ↦ abs_le.mp ((hB x).trans (lt_add_one _).le)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem integral_uniform_limit (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    {F : ℝ → X → ℝ} {L : X → ℝ} (hL : Continuous L)
    (hF : ∀ᶠ t in atTop, Continuous (F t)) (h : TendstoUniformly F L atTop) :
    Tendsto (fun t ↦ ∫ x, F t x ∂(positiveVolumeMeasure h₀ Ω)) atTop
      (𝓝 (∫ x, L x ∂(positiveVolumeMeasure h₀ Ω))) := by
  let : IsFiniteMeasure (positiveVolumeMeasure h₀ Ω) := positiveVolumeMeasure_isFiniteMeasure h₀ Ω
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  refine tendsto_integral_filter_of_norm_le_const (hF.mono fun _ ht ↦ ht.aestronglyMeasurable)
    ⟨C+1,?_⟩ (Eventually.of_forall h.tendsto_at)
  filter_upwards [Metric.tendstoUniformly_iff.mp h 1 one_pos] with t ht
  refine Eventually.of_forall fun x ↦ ?_
  have hh := norm_sub_norm_le (F t x) (L x)
  have hd := ht x
  rw [dist_comm,dist_eq_norm] at hd
  linarith only [hh,hd,hC x (mem_univ _)]

/-- Strict positivity needs a nonempty space. This formulation includes
the empty manifold, where the integral vanishes. -/
theorem integral_positiveVolumeMeasure_exp_pos_iff (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    {L : X → ℝ} (hL : Continuous L) :
    0 < (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) ↔ Nonempty X := by
  let : IsFiniteMeasure (positiveVolumeMeasure h₀ Ω) := positiveVolumeMeasure_isFiniteMeasure h₀ Ω
  let : (positiveVolumeMeasure h₀ Ω).IsOpenPosMeasure := positiveVolumeMeasure_isOpenPosMeasure h₀ Ω
  constructor
  · intro h
    by_contra hn
    let : IsEmpty X := not_nonempty_iff.mp hn
    rw [integral_of_isEmpty] at h
    exact lt_irrefl _ h
  · rintro ⟨x⟩
    exact hL.rexp.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ (Real.exp_pos _).le)
      (x := x) (Real.exp_pos _).ne'

/-- A representative of the normalized potential yields uniform convergence
of the volume densities and the first mass limit on p. 42. -/
theorem negative_density_and_mass_tendsto (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) :
    ∃ L : X → ℝ, Continuous L ∧ TendstoUniformly (fun t x ↦ φ t x) L atTop ∧
      TendstoUniformly (fun t x ↦ Real.exp (φ t x + deriv (fun s ↦ φ s x) t))
        (fun x ↦ Real.exp (L x)) atTop ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t)
        ∂(positiveVolumeMeasure h₀ Ω)) atTop
        (𝓝 (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω))) := by
  obtain ⟨_,_,_,_,hu⟩ := negative_uniform_convergence h₀ hη Ω hχ
  obtain ⟨L,hL,hφ,_⟩ := hu w φ hi H
  have hd := negative_normalized_speed_tendsto h₀ hη Ω hχ hi H
  have hsum : TendstoUniformly (fun t x ↦ φ t x + deriv (fun s ↦ φ s x) t) L atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hφ _ (half_pos hε),
      Metric.tendstoUniformly_iff.mp hd _ (half_pos hε)] with t ht ht' x
    have h₁ := ht x
    have h₂ := ht' x
    rw [Real.dist_eq, abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  have hc := exp_uniform_limit hL hsum
  refine ⟨L,hL,hφ,hc,integral_uniform_limit h₀ Ω hL.rexp ?_ hc⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hp := ((H _ (add_pos ht one_pos)).2 t ⟨ht.le,lt_add_one _⟩).2.1
  simp_rw [negative_speed_eq Ω H t ht,add_sub_cancel,kahlerLog_eq hp Ω]
  exact (volumeLogRatio (kahlerVolume (w t) hp) Ω).contMDiff.continuous.rexp

/-- The cohomological side of the mass limit needs no positivity assumption
on the limiting class. The representative χ can be any closed representative. -/
theorem normalized_topPowerIntegral_tendsto (h₀ : IsKahler w₀) (hw : IsNormalizedFlow w₀ w)
    (hclass : classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀) :
    Tendsto (fun t ↦ topPowerIntegral h₀ (w t)) atTop (𝓝 (topPowerIntegral h₀ χ)) := by
  obtain ⟨p,_,hp⟩ := topPowerIntegral_polynomial h₀ χ (w₀ - χ)
  have h := (p.continuous.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
  rw [hp,zero_smul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Function.comp_apply,hp]
  apply topPowerIntegral_eq_of_class_eq h₀
  rw [map_add,map_smul,map_sub (classOf n X) w₀ χ,normalized_flow_class hw h₀ ht,hclass]
  module

/-- The exponential in the normalized scalar equation gives exactly the
top-power mass at each positive time, for every background volume Ω. -/
theorem normalized_exp_integral_eq_topPowerIntegral (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) {φ : ℝ → FunR}
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t) ∂(positiveVolumeMeasure h₀ Ω)) =
      topPowerIntegral h₀ (w t) := by
  have hp := ((H _ (add_pos ht one_pos)).2 t ⟨ht.le,lt_add_one _⟩).2.1
  rw [← integral_kahlerVolume_one h₀ hp,integral_positiveVolumeMeasure_eq_integral_volumeRatio
    h₀ (kahlerVolume (w t) hp) Ω]
  simp_rw [negative_speed_eq Ω H t ht,add_sub_cancel,kahlerLog_eq hp Ω,mul_one]

/-- The two limits on p. 42 agree. The right side works for any representative
of the limiting cohomology class, including ones that are not positive. -/
theorem negative_potential_mass (h₀ : IsKahler w₀) (hη : IsKahler χ)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) :
    ∃ L : X → ℝ, Continuous L ∧ TendstoUniformly (fun t x ↦ φ t x) L atTop ∧
      TendstoUniformly (fun t x ↦ Real.exp (φ t x + deriv (fun s ↦ φ s x) t))
        (fun x ↦ Real.exp (L x)) atTop ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t)
        ∂(positiveVolumeMeasure h₀ Ω)) atTop
        (𝓝 (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω))) ∧
      (0 < (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) ↔ Nonempty X) ∧
      ∀ b : ↥(closedForms n X), classOf n X b = -(2 * Real.pi) • firstChernClass w₀ h₀ →
        (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) = topPowerIntegral h₀ b := by
  obtain ⟨L,hL,hφ,hρ,hμ⟩ := negative_density_and_mass_tendsto h₀ hη Ω hχ hi H
  refine ⟨L,hL,hφ,hρ,hμ,integral_positiveVolumeMeasure_exp_pos_iff h₀ Ω hL,?_⟩
  intro b hb
  have hw := (normalized_iff_potential (w₀ := w₀) (w := w) Ω hχ).mpr ⟨φ,hi,H⟩
  refine tendsto_nhds_unique hμ ((normalized_topPowerIntegral_tendsto h₀ hw hb).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (normalized_exp_integral_eq_topPowerIntegral h₀ Ω H ht).symm

/-- The negative-class mass limit with a single limiting potential chosen
before all initial metrics and all solutions. No existence of a flow, or
smooth convergence of the metrics, is assumed in the construction. -/
theorem negative_class_limit_mass (h₀ : IsKahler w₀)
    (hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X) :
    ∃ (χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (L : X → ℝ),
      IsKahler χ ∧ classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ ∧
      ricciVolume Ω = -χ ∧
      ∀ (a₀ : ↥(closedForms n X)) (ha₀ : IsKahler a₀)
        (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow a₀ w →
        Continuous L ∧
        (0 < (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) ↔ Nonempty X) ∧
        (∀ b : ↥(closedForms n X), classOf n X b = -(2 * Real.pi) • firstChernClass w₀ h₀ →
          (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) = topPowerIntegral ha₀ b) ∧
        ∃ φ : ℝ → FunR, φ 0 = 0 ∧
          (∀ T : ℝ, 0 < T →
            SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
            ∀ t ∈ Ico 0 T,
              w t = Real.exp (-t) • a₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
              IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
                (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) ∧
          TendstoUniformly (fun t x ↦ φ t x) L atTop ∧
          TendstoUniformly (fun t x ↦ deriv (fun s ↦ φ s x) t) (fun _ ↦ 0) atTop ∧
          TendstoUniformly (fun t x ↦ Real.exp (φ t x + deriv (fun s ↦ φ s x) t))
            (fun x ↦ Real.exp (L x)) atTop ∧
          Tendsto (fun t ↦ ∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t)
            ∂(positiveVolumeMeasure h₀ Ω)) atTop
            (𝓝 (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω))) := by
  obtain ⟨χ,Ω,L,hη,hclass,hχ,_,hall⟩ := negative_class_potentials h₀ hneg
  refine ⟨χ,Ω,L,hη,hclass,hχ,?_⟩
  intro a₀ ha₀ w hw
  obtain ⟨_,_,_,hsol⟩ := hall a₀ ha₀
  obtain ⟨_,φ,hi,H,hlim⟩ := hsol w hw
  obtain ⟨l,hl,hφ,hρ,hμ,hpos,he⟩ := negative_potential_mass ha₀ hη Ω hχ hi H
  have hEq : l = L := funext fun x ↦ tendsto_nhds_unique (hφ.tendsto_at x) (hlim x)
  subst l
  rw [positiveVolumeMeasure_independent ha₀ h₀ Ω]
  refine ⟨hl,hpos,?_,φ,hi,H,hφ,negative_normalized_speed_tendsto ha₀ hη Ω hχ hi H,hρ,hμ⟩
  intro b hb
  rw [firstChernClass_eq h₀ ha₀] at hb
  exact he b hb

end KAWA
