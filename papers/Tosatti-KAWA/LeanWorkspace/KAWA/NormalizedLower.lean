module

public import LeanWorkspace.KAWA.NormalizedPotential
public import LeanWorkspace.KAWA.BarrierWeight
public import LeanWorkspace.KAWA.MetricOrder
public import LeanWorkspace.KAWA.DeterminantOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # KAWA §5, the uniform lower bound (5.6)

Work on each finite closed cylinder in the original time variable. A maximum
of the weighted inverse volume either occurs initially or gives a bound on
the reverse trace. Comparing determinants then gives a lower volume bound,
including in dimension zero. The constant is independent of the cylinder.
-/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t ε : ℝ}
  {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The exponential of a singular test function attains a positive maximum
on a finite closed cylinder if the pole complement has a point. -/
theorem exists_singular_max_on {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {v : A → ℝ} {f : A × ℝ → ℝ} {x : A} (hv : Continuous v)
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (hx : 0 < v x) (hT : 0 ≤ T) :
    ∃ y : A, 0 < v y ∧ ∃ s ∈ Icc 0 T,
      ∀ z : A, 0 < v z → ∀ r ∈ Icc 0 T, Real.log (v z) + f (z,r) ≤ Real.log (v y) + f (y,s) := by
  let F := fun p : A × ℝ ↦ v p.1 * Real.exp (f p)
  have hF : ContinuousOn F (univ ×ˢ Icc 0 T) :=
    (hv.comp continuous_fst).continuousOn.mul hc.rexp
  have h₀ : (x,0) ∈ (univ : Set A) ×ˢ Icc 0 T := ⟨mem_univ _,le_rfl,hT⟩
  obtain ⟨⟨y,s⟩,hy,hm⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn ⟨_,h₀⟩ hF
  have hp : 0 < v y * Real.exp (f (y,s)) :=
    (mul_pos hx (Real.exp_pos _)).trans_le (hm h₀)
  have hy' := pos_of_mul_pos_left hp (Real.exp_pos _).le
  refine ⟨y,hy',s,hy.2,?_⟩
  intro z hz r hr
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hz, Real.exp_add, Real.exp_log hy']
  exact hm (show (z,r) ∈ (univ : Set A) ×ˢ Icc 0 T from ⟨mem_univ _,hr⟩)

private theorem log_lower_from_scaled_trace (h₀ : IsKahler w₀) (hb : IsKahler b)
    (Ω : PositiveVolume n X) {a c : ℝ} (hc : 0 < c)
    (x : X) (h : c * metricTrace hb w₀ x ≤ a) :
    kahlerLog (c • w₀) Ω x ≤ kahlerLog (a • b) Ω x := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hm := matrix_le_trace_mul (metricMatrix_posDef hb e hz)
    (metricMatrix_posDef h₀ e hz).posSemidef
  rw [← metricTrace_apply hb w₀ e hz, e.val.left_inv hx, Complex.coe_smul] at hm
  have hle : metricMatrix (c • w₀) e (e.val x) ≤ metricMatrix (a • b) e (e.val x) := by
    rw [metricMatrix_smul,metricMatrix_smul]
    have hsm := smul_le_smul_of_nonneg_left hm hc.le
    rw [smul_smul] at hsm
    exact hsm.trans (smul_le_smul_of_nonneg_right h (metricMatrix_posDef hb e hz).posSemidef.nonneg)
  have hd := (Complex.le_def.mp (det_le_det_of_posDef
    (metricMatrix_posDef (h₀.smul hc) e hz) hle)).1
  have hΩ := Ω.positive e _ hz
  exact Real.log_le_log (div_pos (mul_pos (factorial_pos_real n)
    (metricMatrix_det_pos (h₀.smul hc) e hz)) hΩ)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (factorial_pos_real n).le) hΩ.le)

private theorem log_lower_at_weighted_max (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (hu : Continuous u)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z))
    (ht : t ∈ Ioo 0 T) (x : X) (hx : 0 < u x)
    (hm : ∀ z, 0 < u z → ∀ r ∈ Icc 0 t,
      Real.log (u z) + (n * Real.log (1+r) - kahlerLog (w r) Ω z) ≤
        Real.log (u x) + (n * Real.log (1+t) - kahlerLog (w t) Ω x)) :
    kahlerLog ((ε / (n+1 : ℝ)) • w₀) Ω x ≤ kahlerLog (w t) Ω x - n * Real.log (1+t) := by
  have hp := hw.2.2.choose t ⟨ht.1.le, ht.2⟩
  have ht' : 0 < 1 + t := add_pos one_pos ht.1
  have hd := ((((hasDerivAt_id' t).const_add 1).log ht'.ne').const_mul (n : ℝ)).fun_sub
    (hw.hasDerivAt_kahlerLog Ω ht hp x)
  have hd' := left_deriv_nonneg_at_max ht.1 hd.hasDerivWithinAt
    (fun s hs ↦ le_of_add_le_add_left (hm x hx s hs))
  let F := volumeLogRatio (kahlerVolume (w t) hp) Ω
  have hmin : IsLocalMin (fun y ↦ F y - (Real.log ∘ u) y) x := by
    filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    have h := hm y hy t ⟨ht.1.le,le_rfl⟩
    rw [kahlerLog_eq hp Ω] at h
    change F x - Real.log (u x) ≤ F y - Real.log (u y)
    unfold F
    linarith only [h]
  have hshift : w₀ + (1 : ℝ) • (χ - w₀) = χ := by rw [one_smul]; abel
  have hL := barrier_trace_lower_at_min (U := {y | 0 < u y}) (w₀ := w₀) (S := 1)
    (χ := χ - w₀) (ε := ε) hp hx (hreg x hx) F hmin (by
      rw [hshift]
      exact hbar)
  rw [hshift] at hL
  have he := neg_scalar_sub_laplacian_log hp Ω hχ x
  have htr : ε * metricTrace hp w₀ x ≤ (n : ℝ) * (1+t)⁻¹ := by
    rw [one_div] at hd'
    unfold F at hL
    linarith only [hd',hL,he]
  have ha := inv_pos.mpr ht'
  have hc : 0 < ε / (n+1 : ℝ) := by positivity
  have h := log_lower_from_scaled_trace h₀ hp Ω (a := (1+t)⁻¹) hc x (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (n+1 : ℝ))]
    linarith only [htr,ha])
  rw [kahlerLog_smul hp ha, Real.log_inv, mul_neg, ← sub_eq_add_neg] at h
  exact h

private theorem original_lower (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ t ∈ Ico 0 T, ∀ x : X, 0 < u x →
        Real.log (u x) ≤ kahlerLog (w t) Ω x - n * Real.log (1+t) + C := by
  let c : ℝ := ε / (n+1 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hcont (a : ↥(closedForms n X)) (ha : IsKahler a) : Continuous (kahlerLog a Ω) := by
    rw [kahlerLog_eq ha Ω]
    exact (volumeLogRatio (kahlerVolume a ha) Ω).contMDiff.continuous
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont _ h₀).continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hcont _ (h₀.smul hc)).continuousOn
  let C := max 1 (max B D)
  refine ⟨C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro T w hw t ht x hx
  let f := fun p : X × ℝ ↦ (n : ℝ) * Real.log (1 + p.2) - kahlerLog (w p.2) Ω p.1
  have hf : ContinuousOn f (univ ×ˢ Icc 0 t) := by
    have hlog : ContinuousOn (fun p : X × ℝ ↦ Real.log (1 + p.2)) (univ ×ˢ Icc 0 t) :=
      (continuous_const.add continuous_snd).continuousOn.log fun _ hp ↦
        (add_pos_of_pos_of_nonneg one_pos hp.2.1).ne'
    have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact (continuousOn_const.mul hlog).sub
      ((hw.1.continuousOn_kahlerLog hw.2.2.choose Ω).mono (prod_mono_right hsub))
  obtain ⟨y,hy,s,hs,hm⟩ := exists_singular_max_on hu hf hx ht.1
  have hmax := hm x hx t ⟨ht.1,le_rfl⟩
  have hlog := Real.log_nonpos (hn y) (hb y)
  unfold f at hmax
  rcases hs.1.eq_or_lt with he|hp
  · have hby : -C ≤ kahlerLog w₀ Ω y := by
      have h := hB y (mem_univ y)
      rw [Real.norm_eq_abs] at h
      exact (abs_le.mp (h.trans ((le_max_left B D).trans (le_max_right 1 _)))).1
    rw [← he,hw.2.1,add_zero,Real.log_one,mul_zero] at hmax
    linarith only [hmax,hby,hlog]
  · have hdy : -C ≤ kahlerLog (c • w₀) Ω y := by
      have h := hD y (mem_univ y)
      rw [Real.norm_eq_abs] at h
      exact (abs_le.mp (h.trans ((le_max_right B D).trans (le_max_right 1 _)))).1
    have hl := log_lower_at_weighted_max hw h₀ Ω hχ hu hreg hε hbar
      (show s ∈ Ioo 0 T from ⟨hp,hs.2.trans_lt ht.2⟩) y hy
      (fun z hz r hr ↦ hm z hz r ⟨hr.1,hr.2.trans hs.2⟩)
    linarith only [hmax,hdy.trans hl,hlog]

/-- The lower bound for the normalized log volume on the positive locus
of the continuous weight. The constant precedes the choice of solution. -/
theorem normalized_weight_log_lower (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, 0 < u x → Real.log (u x) ≤ kahlerLog (w t) Ω x + C := by
  obtain ⟨C,hC,h⟩ := original_lower h₀ Ω hχ hu hn hb hreg hε hbar
  refine ⟨C,hC,?_⟩
  intro w hw t ht x hx
  have hv := denormalize_isFlow hw (Real.exp t) (Real.exp_pos _) le_top
  have hs : Real.exp t - 1 ∈ Ico 0 (Real.exp t) :=
    ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht),sub_lt_self _ one_pos⟩
  have hp := hv.2.2.choose _ hs
  have hl := h _ _ hv _ hs x hx
  have he := kahlerLog_smul hp (Real.exp_pos (-t)) Ω x
  change kahlerLog (normalizeFlow (denormalizeFlow w) t) Ω x = _ at he
  rw [normalize_denormalize,Real.log_exp] at he
  rw [add_sub_cancel, Real.log_exp] at hl
  linarith only [he,hl]

/-- Equation (5.6) as a log-volume estimate including the poles. -/
theorem normalized_log_lower (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ψ x ≤ ((kahlerLog (w t) Ω x + C : ℝ) : WithBot ℝ) := by
  have hshift : w₀ + (1 : ℝ) • (χ - w₀) = χ := by rw [one_smul]; abel
  obtain ⟨hu,hn,hb,hreg,H⟩ := singular_weight_data (w₀ := w₀) (χ := χ - w₀) (T := 1)
    (ε := ε) ψ hψ hneg hs (by rw [hshift]; exact hbar)
  rw [hshift] at H
  obtain ⟨C,hC,h⟩ := normalized_weight_log_lower h₀ Ω hχ hu hn hb hreg hε H
  refine ⟨C,hC,?_⟩
  intro w hw t ht x
  rcases eq_or_ne (ψ x) ⊥ with hx|hx
  · rw [hx]
    exact bot_le
  have hp := singularExp_pos_iff.mpr hx
  have hl := h w hw t ht x hp
  rw [← log_singularExp_of_pos hp, WithBot.coe_le_coe]
  exact hl

/-- Equation (5.6) for every scalar solution of (5.3), with the
time derivative at zero taken from the right. -/
theorem normalized_sum_lower (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), ∀ φ : ℝ → FunR,
      φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, ∀ x : X,
        ψ x ≤ ((φ t x + derivWithin (fun s ↦ φ s x) (Ico 0 T) t + C : ℝ) : WithBot ℝ) := by
  obtain ⟨C,hC,h⟩ := normalized_log_lower h₀ Ω hχ ψ hψ hneg hs hε hbar
  refine ⟨C,hC,?_⟩
  intro w φ hi he T hT t ht x
  have hw : IsNormalizedFlow w₀ w := (normalized_iff_potential Ω hχ).mpr ⟨φ,hi,he⟩
  rw [(((he T hT).2 t ht).2.2 x).derivWithin (uniqueDiffOn_Ico 0 T t ht),add_sub_cancel]
  exact h w hw t ht.1 x

end KAWA
