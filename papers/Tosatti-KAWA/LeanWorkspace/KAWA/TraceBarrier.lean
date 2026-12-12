module

public import LeanWorkspace.KAWA.FlowSpeed
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The maximum principle step in KAWA Theorem 3.9

The differential inequality (3.24) is an explicit input. The potential and
speed bounds, the cancelling heat equation and the estimate up to the open
right endpoint are derived for solutions of the geometric flow.
-/

public section
namespace KAWA
open Matrix Set Filter
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T S : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem trace_on_chart (h₀ : IsKahler w₀) (a : ↥(closedForms n X))
    (e : Chart n X) (x : X) (hx : x ∈ e.val.source) :
    metricTrace h₀ a x =
      ((metricMatrix w₀ e (e.val x))⁻¹ * metricMatrix a e (e.val x)).trace.re := by
  have h := metricTrace_apply h₀ a e (e.val.map_source hx)
  rw [e.val.left_inv hx] at h
  have h' := congrArg Complex.re h
  exact h'

/-- Joint continuity of the relative trace, up to the initial time. -/
theorem SmoothMetricFamily.continuousOn_metricTrace (h : SmoothMetricFamily w T)
    (h₀ : IsKahler w₀) :
    ContinuousOn (fun p : X × ℝ ↦ metricTrace h₀ (w p.2) p.1) (univ ×ˢ Ico 0 T) := by
  rintro ⟨x,t⟩ hp
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let j := fun p : X × ℝ ↦ (p.2, e.val p.1)
  have hj : ContinuousAt j (x,t) :=
    continuous_snd.continuousAt.prodMk ((e.val.continuousAt hx).comp continuous_fst.continuousAt)
  have hu : ∀ᶠ p in 𝓝[univ ×ˢ Ico 0 T] (x,t), p.1 ∈ e.val.source :=
    continuous_fst.continuousAt.continuousWithinAt.eventually (e.val.open_source.eventually_mem hx)
  have hj' : Tendsto j (𝓝[univ ×ˢ Ico 0 T] (x,t)) (𝓝[Ico 0 T ×ˢ e.val.target] (j (x,t))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.continuousWithinAt, ?_⟩
    filter_upwards [hu, self_mem_nhdsWithin] with p he hs
    exact ⟨hs.2, e.val.map_source he⟩
  have hw : ContinuousWithinAt (fun p : X × ℝ ↦ metricMatrix (w p.2) e (e.val p.1))
      (univ ×ˢ Ico 0 T) (x,t) :=
    ((h e).continuousOn _ ⟨hp.2, e.val.map_source hx⟩).tendsto.comp hj'
  have hi : ContinuousAt (fun p : X × ℝ ↦ (metricMatrix w₀ e (e.val p.1))⁻¹) (x,t) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    exact (metricMatrix_inv_smooth h₀ e (e.val.map_source hx) i k).continuousAt.comp
      (f := fun p : X × ℝ ↦ e.val p.1) hj.snd
  let L := Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  have hc := L.continuous.continuousAt.comp_continuousWithinAt (hi.continuousWithinAt.mul hw)
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  exact hu.mono fun p he ↦ trace_on_chart h₀ _ e p.1 he

variable [NeZero n]

/-- Logarithm of the trace as an actual smooth spatial function. -/
@[expose] noncomputable def logMetricTrace (h₀ : IsKahler w₀) (hb : IsKahler b) : FunR := by
  refine ⟨fun x ↦ Real.log (metricTrace h₀ b x), fun x ↦ ?_⟩
  have hd : ContDiffAt ℝ ∞ Real.log (metricTrace h₀ b x) :=
    ContDiffAt.log (f := id) contDiffAt_id (metricTrace_pos h₀ hb x).ne'
  exact (contMDiffAt_iff_contDiffAt.mpr hd).comp x ((metricTrace h₀ b).contMDiff x)

private theorem log_trace_deriv (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (x : X) :
    DifferentiableAt ℝ (fun s ↦ Real.log (metricTrace h₀ (w s) x)) t := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hd := (hw.hasDerivWithinAt_metricMatrix ⟨ht.1.le, ht.2⟩ hp e
    (e.val.map_source hx)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  let L := Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let A := (LinearMap.mulLeft ℝ (metricMatrix w₀ e (e.val x))⁻¹).toContinuousLinearMap
  have hd' : DifferentiableAt ℝ (fun s ↦ metricTrace h₀ (w s) x) t := by
    simp only [trace_on_chart h₀ _ e x hx]
    exact ((L.comp A).hasFDerivAt.comp_hasDerivAt t hd).differentiableAt
  exact hd'.log (metricTrace_pos h₀ hp x).ne'

omit [NeZero n] in
private theorem trace_aux_deriv (hw : IsKahlerRicciFlow w₀ w T) (Ω : PositiveVolume n X)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (x : X) :
    HasDerivAt (fun s ↦ s * kahlerLog (w s) Ω x -
      flowPotential hw.1 hw.2.2.choose Ω s x - (n : ℝ) * s)
      (t * (-scalarCurvature (w t) hp x) - (n : ℝ)) t := by
  have hd := (flowPotential_deriv hw.1 hw.2.2.choose Ω (t := t) ⟨ht.1.le, ht.2⟩ x).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  have h := ((((hasDerivAt_id' t).fun_mul (hw.hasDerivAt_kahlerLog Ω ht hp x)).fun_sub
    hd).fun_sub ((hasDerivAt_id' t).const_mul (n : ℝ)))
  convert h using 1
  ring

/-- KAWA, p. 22. The only local parabolic estimate assumed here is (3.24). -/
theorem trace_barrier (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) (C₀ : ℝ)
    (hheat : ∀ t (ht : t ∈ Ioo 0 T), ∀ x : X,
      let hp := hw.2.2.choose t ⟨ht.1.le, ht.2⟩
      deriv (fun s ↦ Real.log (metricTrace h₀ (w s) x)) t -
        complexLaplacian hp (logMetricTrace h₀ hp) x ≤ C₀ * metricTrace hp w₀ x)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : X) :
    Real.log (metricTrace h₀ (w t) x) + C₀ * (t * kahlerLog (w t) Ω x -
      flowPotential hw.1 hw.2.2.choose Ω t x - (n : ℝ) * t) ≤ Real.log n := by
  let φ := flowPotential hw.1 hw.2.2.choose Ω
  let Q := fun p : X × ℝ ↦ Real.log (metricTrace h₀ (w p.2) p.1) +
    C₀ * (p.2 * kahlerLog (w p.2) Ω p.1 - φ p.2 p.1 - (n : ℝ) * p.2)
  have hcont : ContinuousOn Q (univ ×ˢ Ico 0 T) :=
    ((hw.1.continuousOn_metricTrace h₀).log
      (fun p hp ↦ (metricTrace_pos h₀ (hw.2.2.choose _ hp.2) p.1).ne')).add
      (continuousOn_const.mul (((continuousOn_snd.mul
        (hw.1.continuousOn_kahlerLog hw.2.2.choose Ω)).sub
          (flowPotential_continuous hw.1 hw.2.2.choose Ω)).sub
            (continuousOn_const.mul continuousOn_snd)))
  have hi (y : X) : Q (y,0) ≤ Real.log n := by
    have hzero : φ 0 y = 0 := by
      unfold φ
      rw [flowPotential_zero hw.1 hw.2.2.choose Ω (ht.1.trans_lt ht.2)]
      rfl
    simp only [Q, hw.2.1, metricTrace_self, hzero, zero_mul, mul_zero, sub_zero, add_zero, le_refl]
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine parabolic_maximum (f := Q) (hcont.mono (prod_mono_right hsub)) hi ?_ x
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  intro s hs y hm
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hu : s ∈ Ico 0 T := ⟨hs.1.le, hs'.2⟩
  have hp := hw.2.2.choose s hu
  let ψ := volumeLogRatio (kahlerVolume (w s) hp) Ω
  let H := logMetricTrace h₀ hp + C₀ • (s • ψ - φ s)
  have hm' : IsLocalMax (⇑H) y := by
    refine Eventually.of_forall fun z ↦ ?_
    have he (u : X) : Q (u,s) = H u - C₀ * ((n : ℝ) * s) := by
      simp only [Q, kahlerLog_eq hp Ω, mul_sub C₀ _ ((n : ℝ) * s), ← add_sub_assoc]
      rfl
    exact (sub_le_sub_iff_right (C₀ * ((n : ℝ) * s))).mp
      ((he z).symm.trans_le ((hm z).trans_eq (he y)))
  have hL := (complexLaplacian_maximum hp H hm').2
  unfold H at hL
  rw [map_add, map_smul] at hL
  change complexLaplacian hp (logMetricTrace h₀ hp) y +
    C₀ * complexLaplacian hp (s • ψ - φ s) y ≤ 0 at hL
  have he := heat_first hp (φ s) s (hw.potential_form Ω hχ hu) Ω hχ y
  have hb := hheat s hs' y
  dsimp only at hb
  refine ⟨_, ((log_trace_deriv hw h₀ hs' hp y).hasDerivAt.fun_add
    ((trace_aux_deriv hw Ω hs' hp y).const_mul C₀)).hasDerivWithinAt, ?_⟩
  linarith only [hb, hL, congrArg (fun a ↦ C₀ * a) he]

/-- Uniform trace estimate from the local differential inequality.
The constant is fixed before choosing the solution, time, or point. -/
theorem flow_trace_bound_of_log_heat (hT : 0 < T) (hTS : T < S)
    (hB : ∀ t ∈ Icc 0 S, IsKahler (w₀ + t • χ)) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (h₀ : IsKahler w₀) (C₀ : ℝ) (hc : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x : X,
        let hp := hw.2.2.choose t ⟨ht.1.le, ht.2⟩
        deriv (fun s ↦ Real.log (metricTrace h₀ (w s) x)) t -
          complexLaplacian hp (logMetricTrace h₀ hp) x ≤ C₀ * metricTrace hp w₀ x) →
      ∀ t ∈ Ico 0 T, ∀ x : X, metricTrace h₀ (w t) x ≤ C := by
  obtain ⟨P, _, hφ⟩ := flow_potential_bound hT hTS hB Ω hχ
  obtain ⟨D, hD, hd⟩ := flow_speed_bound hT hTS hB Ω hχ
  refine ⟨Real.exp (Real.log n + C₀ * (T * D + P + (n : ℝ) * T)), Real.exp_pos _, ?_⟩
  intro w hw hheat t ht x
  have ha := trace_barrier hw h₀ Ω hχ C₀ hheat ht x
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hd w hw t ht x)).1 ht.1
  have h2 := mul_le_mul_of_nonneg_right ht.2.le hD.le
  have h3 := (abs_le.mp (hφ w hw t ht x)).2
  have h4 := mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg (α := ℝ) n)
  have h5 : -(T * D + P + (n : ℝ) * T) ≤
      t * kahlerLog (w t) Ω x - flowPotential hw.1 hw.2.2.choose Ω t x - (n : ℝ) * t := by
    linarith only [h1, h2, h3, h4]
  apply (Real.log_le_iff_le_exp (metricTrace_pos h₀ (hw.2.2.choose t ht) x)).mp
  linarith only [ha, mul_le_mul_of_nonneg_left h5 hc]

end KAWA
