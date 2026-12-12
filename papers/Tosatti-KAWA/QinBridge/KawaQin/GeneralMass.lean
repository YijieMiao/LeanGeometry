module

public import KawaQin.NegativeMass
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mass of the limit in KAWA §5, including the case with poles

Put F(t) = ∫ exp(φ(t)) Ω and let G(t) be the top-power mass.
The inequalities F + F' ≤ G ≤ exp(C(1+t)exp(−t)) F, together with
a sequence along which F' tends to zero, determine the limit without
assuming pointwise convergence of the time derivatives.
-/

public section
namespace KAWA
open Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

private theorem mass_limit_of_derivative_bounds {F G D d : ℝ → ℝ} {a b : ℝ}
    (hF : Tendsto F atTop (𝓝 a)) (hG : Tendsto G atTop (𝓝 b))
    (hd : Tendsto d atTop (𝓝 0)) (hD : ∀ t : ℝ, 0 < t → HasDerivAt F (D t) t)
    (hl : ∀ t : ℝ, 0 < t → F t + D t ≤ G t)
    (hu : ∀ t : ℝ, 0 < t → G t ≤ Real.exp (d t) * F t) : a = b := by
  have ht : Tendsto (fun t : ℝ ↦ t+1) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ (lt_add_one t).le) tendsto_id
  have h' : ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ F (s+1)) (D (t+1)) (Ico 0 T) t := by
    intro T _ t ht
    have h := (hD _ (ht.1.trans_lt (lt_add_one _))).scomp t ((hasDerivAt_id' t).add_const 1)
    simpa only [Function.comp_def,one_smul] using h.hasDerivWithinAt (s := Ico 0 T)
  obtain ⟨u,hu₀,hut,hD₀⟩ := normalized_speed_zero_sequence h' (hF.comp ht)
  have hv := ht.comp hut
  apply le_antisymm
  · have h := (hF.comp hv).add hD₀
    rw [add_zero] at h
    exact le_of_tendsto_of_tendsto h (hG.comp hv)
      (Eventually.of_forall fun k ↦ hl _ ((Nat.cast_nonneg k).trans_lt
        ((hu₀ k).1.trans (lt_add_one _))))
  · have h := hd.rexp.mul hF
    rw [Real.exp_zero,one_mul] at h
    exact le_of_tendsto_of_tendsto hG h ((eventually_gt_atTop (0 : ℝ)).mono hu)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem normalized_exp_integral_deriv (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ Real.exp (φ t x) * (kahlerLog (w t) Ω x - φ t x))
      (positiveVolumeMeasure h₀ Ω) ∧
    HasDerivAt (fun s ↦ ∫ x, Real.exp (φ s x) ∂(positiveVolumeMeasure h₀ Ω))
      (∫ x, Real.exp (φ t x) * (kahlerLog (w t) Ω x - φ t x)
        ∂(positiveVolumeMeasure h₀ Ω)) t := by
  let μ := positiveVolumeMeasure h₀ Ω
  let : IsFiniteMeasure μ := positiveVolumeMeasure_isFiniteMeasure h₀ Ω
  let D (s : ℝ) (x : X) := Real.exp (φ s x) * (kahlerLog (w s) Ω x - φ s x)
  have hw := (normalized_iff_potential (w₀ := w₀) (w := w) Ω hχ).mpr ⟨φ,hi,H⟩
  have hT := add_pos (add_pos ht one_pos) one_pos
  have hp := (H _ hT).1.continuousOn
  have hl := (hw _ hT).1.continuousOn_kahlerLog (hw _ hT).2.2.choose Ω
  have hc : ContinuousOn (fun p : X × ℝ ↦ D p.2 p.1) (univ ×ˢ Ico 0 (t+1+1)) :=
    hp.rexp.mul (hl.sub hp)
  have hs : Icc 0 (t+1) ⊆ Ico 0 (t+1+1) := fun _ h ↦ ⟨h.1,h.2.trans_lt (lt_add_one _)⟩
  obtain ⟨C,hC⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (prod_mono_right hs))
  have hpt := ((H _ hT).2 t (hs ⟨ht.le,(lt_add_one _).le⟩)).2.1
  have hDt : Continuous (D t) := by
    unfold D
    rw [kahlerLog_eq hpt Ω]
    exact (φ t).contMDiff.continuous.rexp.mul
      ((volumeLogRatio _ _).contMDiff.continuous.sub (φ t).contMDiff.continuous)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x ↦ Real.exp (φ s x))
    (F' := D) (μ := μ) (bound := fun _ ↦ C) (Ioo_mem_nhds ht (lt_add_one _))
    (Eventually.of_forall fun s ↦ (φ s).contMDiff.continuous.rexp.aestronglyMeasurable)
    ((φ t).contMDiff.continuous.rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hDt.aestronglyMeasurable
    (Eventually.of_forall fun x s h ↦ hC (x,s) ⟨mem_univ _,Ioo_subset_Icc_self h⟩)
    (integrable_const _) (Eventually.of_forall fun x s h ↦ ?_)
  have hm := hs (Ioo_subset_Icc_self h)
  exact ((((H _ hT).2 s hm).2.2 x).hasDerivAt (Ico_mem_nhds h.1 hm.2)).exp

private theorem normalized_speed_estimate (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      kahlerLog (w t) Ω x - φ t x ≤ C * (1+t) * Real.exp (-t) := by
  obtain ⟨C,hC,hu⟩ := normalized_speed_upper h₀ Ω hχ
  refine ⟨C,hC,?_⟩
  intro t ht x
  have hT := ht.trans_lt (lt_add_one _)
  have ht' : t ∈ Ico 0 (t+1) := ⟨ht,lt_add_one _⟩
  have h := hu w φ hi H _ hT t ht' x
  rwa [(((H _ hT).2 t ht').2.2 x).derivWithin (uniqueDiffOn_Ico _ _ t ht')] at h

private theorem normalized_exp_potential_tendsto (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    {U : X → ℝ} (hU : ∀ᵐ x ∂(positiveVolumeMeasure h₀ Ω),
      Tendsto (fun t ↦ Real.exp (φ t x)) atTop (𝓝 (U x))) :
    Integrable U (positiveVolumeMeasure h₀ Ω) ∧
    Tendsto (fun t ↦ ∫ x, Real.exp (φ t x) ∂(positiveVolumeMeasure h₀ Ω)) atTop
      (𝓝 (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω))) := by
  let μ := positiveVolumeMeasure h₀ Ω
  let : IsFiniteMeasure μ := positiveVolumeMeasure_isFiniteMeasure h₀ Ω
  obtain ⟨A,_,hA⟩ := normalized_potential_upper w₀ χ Ω h₀
  have hm (t : ℝ) : AEStronglyMeasurable (fun x ↦ Real.exp (φ t x)) μ :=
    (φ t).contMDiff.continuous.rexp.aestronglyMeasurable
  have hb (t : ℝ) (ht : 0 ≤ t) (x : X) : ‖Real.exp (φ t x)‖ ≤ Real.exp A := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hA w φ hi H t ht x)
  refine ⟨(integrable_const (μ := μ) (Real.exp A)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hm hU) ?_,
    tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hm)
      ⟨Real.exp A,(eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ Eventually.of_forall (hb t ht)⟩ hU⟩
  filter_upwards [hU] with x hx
  exact le_of_tendsto hx.norm ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hb t ht x)

/-- If the exponential potentials have an a.e. limit, its mass equals the
limiting cohomological mass. This requires no positivity of the limiting class
and no convergence hypothesis for the speed. -/
theorem normalized_mass_of_ae_exp_limit (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t)
    {U : X → ℝ} (hU : ∀ᵐ x ∂(positiveVolumeMeasure h₀ Ω),
      Tendsto (fun t ↦ Real.exp (φ t x)) atTop (𝓝 (U x))) :
    Integrable U (positiveVolumeMeasure h₀ Ω) ∧
    Tendsto (fun t ↦ ∫ x, Real.exp (φ t x) ∂(positiveVolumeMeasure h₀ Ω)) atTop
      (𝓝 (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω))) ∧
    Tendsto (fun t ↦ ∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t)
      ∂(positiveVolumeMeasure h₀ Ω)) atTop (𝓝 (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω))) ∧
    ∀ b : ↥(closedForms n X), classOf n X b = -(2 * Real.pi) • firstChernClass w₀ h₀ →
      (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω)) = topPowerIntegral h₀ b := by
  let μ := positiveVolumeMeasure h₀ Ω
  let : IsFiniteMeasure μ := positiveVolumeMeasure_isFiniteMeasure h₀ Ω
  let F (t : ℝ) := ∫ x, Real.exp (φ t x) ∂μ
  let D (t : ℝ) := ∫ x, Real.exp (φ t x) * (kahlerLog (w t) Ω x - φ t x) ∂μ
  have hw := (normalized_iff_potential (w₀ := w₀) (w := w) Ω hχ).mpr ⟨φ,hi,H⟩
  obtain ⟨C,_,hu⟩ := normalized_speed_estimate h₀ Ω hχ hi H
  obtain ⟨hI,hF⟩ := normalized_exp_potential_tendsto h₀ Ω hi H hU
  let d (t : ℝ) := C * (1+t) * Real.exp (-t)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
    simpa only [d,pow_one,mul_zero,zero_add,mul_assoc,add_mul,one_mul] using h
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt F (D t) t :=
    (normalized_exp_integral_deriv h₀ Ω hχ hi H ht).2
  have hiF (t : ℝ) : Integrable (fun x ↦ Real.exp (φ t x)) μ :=
    (φ t).contMDiff.continuous.rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg (t : ℝ) (ht : 0 < t) :
      Integrable (fun x ↦ Real.exp (kahlerLog (w t) Ω x)) μ ∧
      (∫ x, Real.exp (kahlerLog (w t) Ω x) ∂μ) = topPowerIntegral h₀ (w t) := by
    have hp := ((H _ (add_pos ht one_pos)).2 t ⟨ht.le,lt_add_one _⟩).2.1
    rw [kahlerLog_eq hp Ω]
    refine ⟨(volumeLogRatio _ _).contMDiff.continuous.rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),?_⟩
    rw [← integral_kahlerVolume_one h₀ hp,
      integral_positiveVolumeMeasure_eq_integral_volumeRatio h₀ (kahlerVolume (w t) hp) Ω]
    simp only [μ,mul_one]
  have hl (t : ℝ) (ht : 0 < t) : F t + D t ≤ topPowerIntegral h₀ (w t) := by
    have hiD := (normalized_exp_integral_deriv h₀ Ω hχ hi H ht).1
    unfold F D
    rw [← (hg t ht).2,← integral_add (hiF t) hiD]
    refine integral_mono ((hiF t).add hiD) (hg t ht).1 (fun x ↦ ?_)
    change Real.exp (φ t x) + Real.exp (φ t x) * (kahlerLog (w t) Ω x - φ t x) ≤ _
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (kahlerLog (w t) Ω x - φ t x))
      (Real.exp_pos (φ t x)).le
    rw [← Real.exp_add,add_sub_cancel] at h
    linarith only [h]
  have hu' (t : ℝ) (ht : 0 < t) : topPowerIntegral h₀ (w t) ≤ Real.exp (d t) * F t := by
    unfold F
    rw [← (hg t ht).2,← integral_const_mul]
    refine integral_mono (hg t ht).1 ((hiF t).const_mul _) (fun x ↦ ?_)
    change Real.exp (kahlerLog (w t) Ω x) ≤ Real.exp (d t) * Real.exp (φ t x)
    rw [← Real.exp_add,Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (hu t ht.le x)
  have he (b : ↥(closedForms n X)) (hb : classOf n X b = -(2 * Real.pi) • firstChernClass w₀ h₀) :
      (∫ x, U x ∂μ) = topPowerIntegral h₀ b :=
    mass_limit_of_derivative_bounds hF (normalized_topPowerIntegral_tendsto h₀ hw hb)
      hd hD hl hu'
  refine ⟨hI,hF,?_,he⟩
  have hb : classOf n X χ = -(2 * Real.pi) • firstChernClass w₀ h₀ := by
    have h := ricciVolume_class h₀ Ω
    rw [hχ,← neg_one_smul ℝ χ,map_smul,neg_one_smul] at h
    rw [neg_smul,← h,neg_neg]
  rw [show (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω)) = _ from he χ hb]
  apply (normalized_topPowerIntegral_tendsto h₀ hw hb).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (normalized_exp_integral_eq_topPowerIntegral h₀ Ω H ht).symm

/-- The exponential potential has a pointwise limit everywhere, possibly
zero. Hence both mass limits hold for every normalized solution, even in
the absence of any prior barrier or regular-set information. -/
theorem normalized_exponential_mass (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    {φ : ℝ → FunR} (hi : φ 0 = 0)
    (H : ∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) :
    ∃ U : X → ℝ, (∀ x, 0 ≤ U x) ∧
      (∀ x, Tendsto (fun t ↦ Real.exp (φ t x)) atTop (𝓝 (U x))) ∧
      Integrable U (positiveVolumeMeasure h₀ Ω) ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (φ t x) ∂(positiveVolumeMeasure h₀ Ω)) atTop
        (𝓝 (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω))) ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t)
        ∂(positiveVolumeMeasure h₀ Ω)) atTop (𝓝 (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω))) ∧
      ∀ b : ↥(closedForms n X), classOf n X b = -(2 * Real.pi) • firstChernClass w₀ h₀ →
        (∫ x, U x ∂(positiveVolumeMeasure h₀ Ω)) = topPowerIntegral h₀ b := by
  obtain ⟨C,hC,hu⟩ := normalized_speed_estimate h₀ Ω hχ hi H
  let d (t : ℝ) := 2*C*(1+t)*Real.exp (-t)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul (2*C)
    simpa only [d,pow_one,mul_zero,zero_add,mul_assoc,add_mul,one_mul] using h
  let G (x : X) (t : ℝ) := Real.exp (φ (max t 1) x + d (max t 1))
  let U (x : X) := ⨅ t, G x t
  have hU (x : X) : Tendsto (fun t ↦ Real.exp (φ t x)) atTop (𝓝 (U x)) := by
    have ha := normalized_potential_antitone (φ := fun t ↦ φ t x)
      (d := fun t ↦ kahlerLog (w t) Ω x - φ t x) (C := 2*C)
      (fun T hT t ht ↦ ((H T hT).2 t ht).2.2 x) (fun t ht ↦
        (hu t (zero_le_one.trans ht) x).trans
          (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left ht hC.le])
            (Real.exp_pos _).le))
    have hG : Antitone (G x) := fun _ _ h ↦ Real.exp_le_exp.mpr
      (ha (le_max_right _ _) (le_max_right _ _) (max_le_max h le_rfl))
    have hb : BddBelow (range (G x)) := ⟨0,forall_mem_range.mpr fun _ ↦ (Real.exp_pos _).le⟩
    have h := (tendsto_atTop_ciInf hG hb).mul (hd.neg.rexp)
    rw [neg_zero,Real.exp_zero,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [G,max_eq_left ht,← Real.exp_add,add_neg_cancel_right]
  exact ⟨U,fun x ↦ ge_of_tendsto (hU x) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    hU,normalized_mass_of_ae_exp_limit h₀ Ω hχ hi H (Eventually.of_forall hU)⟩

/-- A pole set is null for every smooth positive volume as soon as the
weight represents an L¹ function for one smooth positive volume. -/
theorem positiveVolumeMeasure_poles_null (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (ψ : X → WithBot ℝ)
    (hL1 : ∃ (Θ : PositiveVolume n X) (g : X → ℝ), Integrable g (positiveVolumeMeasure h₀ Θ) ∧
      ∀ᵐ x ∂(positiveVolumeMeasure h₀ Θ), ψ x = (g x : WithBot ℝ)) :
    positiveVolumeMeasure h₀ Ω {x | ψ x = ⊥} = 0 := by
  obtain ⟨Θ,g,_,he⟩ := hL1
  have hμ : positiveVolumeMeasure h₀ Ω ≪ positiveVolumeMeasure h₀ Θ := by
    rw [positiveVolumeMeasure_eq_withDensity h₀ Ω Θ]
    exact withDensity_absolutelyContinuous _ _
  apply hμ
  apply measure_mono_null _ (ae_iff.mp he)
  intro x hx
  change ψ x = ⊥ at hx
  exact fun h ↦ WithBot.coe_ne_bot (h.symm.trans hx)

/-- The zero-extension convention in KAWA p. 42. Only the barrier data of
p. 39 and the given normalized flow are used. Existence of such a barrier
is a separate geometric theorem, not assumed to follow from nefness here. -/
theorem normalized_limit_mass_with_barrier (h₀ : IsKahler w₀) (hw : IsNormalizedFlow w₀ w)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ)
    (hψ : UpperSemicontinuous ψ) (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    {ε : ℝ} (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z))
    (hL1 : ∃ (Θ : PositiveVolume n X) (g : X → ℝ), Integrable g (positiveVolumeMeasure h₀ Θ) ∧
      ∀ᵐ x ∂(positiveVolumeMeasure h₀ Θ), ψ x = (g x : WithBot ℝ)) :
    positiveVolumeMeasure h₀ Ω {x | ψ x = ⊥} = 0 ∧
    ∃ (φ : ℝ → FunR) (L : X → ℝ), φ 0 = 0 ∧
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) ∧
      (∀ x, ψ x = ⊥ → L x = 0) ∧
      (∀ x, ψ x ≠ ⊥ → Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x))) ∧
      Integrable (fun x ↦ Real.exp (L x)) (positiveVolumeMeasure h₀ Ω) ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (φ t x) ∂(positiveVolumeMeasure h₀ Ω)) atTop
        (𝓝 (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω))) ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (φ t x + deriv (fun s ↦ φ s x) t)
        ∂(positiveVolumeMeasure h₀ Ω)) atTop
        (𝓝 (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω))) ∧
      (0 < (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) ↔ Nonempty X) ∧
      ∀ b : ↥(closedForms n X), classOf n X b = -(2 * Real.pi) • firstChernClass w₀ h₀ →
        (∫ x, Real.exp (L x) ∂(positiveVolumeMeasure h₀ Ω)) = topPowerIntegral h₀ b := by
  classical
  have hnull := positiveVolumeMeasure_poles_null h₀ Ω ψ hL1
  obtain ⟨φ,hi,H⟩ := (normalized_iff_potential Ω hχ).mp hw
  obtain ⟨_,_,h⟩ := normalized_limit_on_regular h₀ Ω hχ ψ hψ hneg hs hε hbar
  obtain ⟨l,_,hl⟩ := h w φ hi H
  let L (x : X) := if hx : ψ x ≠ ⊥ then l ⟨x,hx⟩ else 0
  have hL (x : X) (hx : ψ x ≠ ⊥) : Tendsto (fun t ↦ φ t x) atTop (𝓝 (L x)) := by
    rw [show L x = l ⟨x,hx⟩ from dite_eq_left hx]
    exact (hl ⟨x,hx⟩).1
  have hae : ∀ᵐ x ∂(positiveVolumeMeasure h₀ Ω), ψ x ≠ ⊥ := by
    simpa only [ae_iff,not_not] using hnull
  obtain ⟨hI,hF,hG,he⟩ := normalized_mass_of_ae_exp_limit (U := fun x ↦ Real.exp (L x))
    h₀ Ω hχ hi H (hae.mono fun x hx ↦ (hL x hx).rexp)
  refine ⟨hnull,φ,L,hi,H,fun x hx ↦ dite_eq_right (not_not.mpr hx),hL,hI,hF,hG,?_,he⟩
  constructor
  · intro hpos
    by_contra hn
    let : IsEmpty X := not_nonempty_iff.mp hn
    rw [integral_of_isEmpty] at hpos
    exact lt_irrefl _ hpos
  · intro hX
    let : (positiveVolumeMeasure h₀ Ω).IsOpenPosMeasure :=
      positiveVolumeMeasure_isOpenPosMeasure h₀ Ω
    exact integral_exp_pos hI

end KAWA
