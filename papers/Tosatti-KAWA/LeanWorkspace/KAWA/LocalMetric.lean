module

public import LeanWorkspace.KAWA.TraceEvolution
public import LeanWorkspace.KAWA.MetricEquivalence
public import LeanWorkspace.KAWA.FiniteTime
public import LeanWorkspace.KAWA.FlowClass
import LeanWorkspace.KAWA.FlowJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Local metric comparison and a finite-time cohomological consequence

In Proposition 4.7 the maximum principle acts on the entire compact
manifold. Only the subsequent use of the speed and potential bounds is
restricted to U. The last statement gives the obstruction to a global
scalar upper bound in Corollary 4.8.
-/

public section
namespace KAWA
open Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

private theorem local_traces_positive_dim [NeZero n] (h₀ : IsKahler w₀) (hT : 0 < T) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T)
      (U : Set X), (∀ x ∈ U, ∀ s (hs : s ∈ Ico 0 T),
        scalarCurvature (w s) (hw.2.2.choose s hs) x ≤ A) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ U,
        metricTrace h₀ (w t) x ≤ C ∧ metricTrace (hw.2.2.choose t ht) w₀ x ≤ C := by
  let Ω := kahlerVolume w₀ h₀
  let χ := -ricciVolume Ω
  have hχ : ricciVolume Ω = -χ := (neg_neg (ricciVolume Ω)).symm
  obtain ⟨K,hK,hh⟩ := log_trace_heat h₀
  obtain ⟨B,hB,hb⟩ := local_potential_speed_of_scalar_upper h₀ Ω hT A
  let M := Real.exp (Real.log n + K * (T * B + B + (n : ℝ) * T))
  let D := M ^ (n - 1) / ((n-1).factorial : ℝ) * Real.exp B
  have hM : 0 < M := Real.exp_pos _
  refine ⟨max M D, hM.trans_le (le_max_left _ _), ?_⟩
  intro w hw U hU t ht x hx
  have hp := hw.2.2.choose t ht
  have hl := hb w hw U hU t ht x hx
  rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin
    (uniqueDiffOn_Ico 0 T t ht)] at hl
  have hv : -B ≤ kahlerLog (w t) Ω x :=
    (abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hl)).1
  have hφ : flowPotential hw.1 hw.2.2.choose Ω t x ≤ B :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hl)
  have htr : metricTrace h₀ (w t) x ≤ M := by
    have ha := trace_barrier hw h₀ Ω hχ K (hh T w hw) ht x
    have hq : -(T * B + B + (n : ℝ) * T) ≤ t * kahlerLog (w t) Ω x -
        flowPotential hw.1 hw.2.2.choose Ω t x - (n : ℝ) * t := by
      linarith only [mul_le_mul_of_nonneg_left hv ht.1,
        mul_le_mul_of_nonneg_right ht.2.le hB.le, hφ,
        mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg (α := ℝ) n)]
    apply (Real.log_le_iff_le_exp (metricTrace_pos h₀ hp x)).mp
    linarith only [ha, mul_le_mul_of_nonneg_left hq hK]
  have hlog : volumeLogRatio Ω (kahlerVolume (w t) hp) x ≤ B := by
    have hzero : volumeLogRatio Ω Ω x = 0 := by
      change logDensityDiff Ω Ω x = 0
      simp only [logDensityDiff, sub_self]
    rw [volumeLogRatio_sub _ _ Ω, hzero, ← kahlerLog_eq hp Ω, zero_sub]
    exact neg_le.mp hv
  refine ⟨htr.trans (le_max_left _ _), le_trans ?_ (le_max_right M D)⟩
  exact (metricTrace_le_exp_log_ratio (NeZero.pos n) hp h₀ x).trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (metricTrace_nonneg h₀ hp x) htr _) (factorial_pos_real _).le)
      (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le
      (div_nonneg (pow_nonneg hM.le _) (factorial_pos_real _).le))

/-- Both relative traces are bounded on U, with the constant chosen before
the solution and the subset. No boundary regularity or boundary data enter. -/
theorem local_traces_of_scalar_upper (h₀ : IsKahler w₀) (hT : 0 < T) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T)
      (U : Set X), (∀ x ∈ U, ∀ s (hs : s ∈ Ico 0 T),
        scalarCurvature (w s) (hw.2.2.choose s hs) x ≤ A) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ U,
        metricTrace h₀ (w t) x ≤ C ∧ metricTrace (hw.2.2.choose t ht) w₀ x ≤ C := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, one_pos, ?_⟩
    intro w hw U hU t ht x hx
    let e : Chart 0 X := ⟨chartAt (Fin 0 → ℂ) x, chart_mem_atlas _ _⟩
    have he : x ∈ e.val.source := mem_chart_source _ _
    have h {a : ↥(closedForms 0 X)} (ha : IsKahler a) (b : ↥(closedForms 0 X)) :
        metricTrace ha b x ≤ 1 := by
      have htr := congrArg Complex.re (metricTrace_apply ha b e (e.val.map_source he))
      rw [e.val.left_inv he, Complex.ofReal_re] at htr
      rw [htr]
      simp [Matrix.trace]
    exact ⟨h h₀ _, h (hw.2.2.choose t ht) _⟩
  let : NeZero n := ⟨hn⟩
  exact local_traces_positive_dim h₀ hT A

/-- Proposition 4.7, the two pointwise metric inequalities on U for all
real tangent directions in every chart. This step does not shrink U. -/
theorem local_metric_of_scalar_upper (h₀ : IsKahler w₀) (hT : 0 < T) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T)
      (U : Set X), (∀ x ∈ U, ∀ s (hs : s ∈ Ico 0 T),
        scalarCurvature (w s) (hw.2.2.choose s hs) x ≤ A) →
      ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ∀ v : Fin n → ℂ,
          C⁻¹ * w₀.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ C * w₀.val e z ![v, Complex.I • v] := by
  obtain ⟨C,hC,h⟩ := local_traces_of_scalar_upper h₀ hT A
  refine ⟨C,hC,?_⟩
  intro w hw U hU t ht e z hz hx v
  by_cases hv : v = 0
  · subst v
    have hzero (a : ↥(closedForms n X)) :
        a.val e z ![(0 : Fin n → ℂ), Complex.I • (0 : Fin n → ℂ)] = 0 :=
      (a.val e z).map_coord_zero (0 : Fin 2) rfl
    simp only [hzero, mul_zero, le_refl, and_self]
  have hp := hw.2.2.choose t ht
  obtain ⟨hu,hl⟩ := h w hw U hU t ht _ hx
  constructor
  · rw [inv_mul_le_iff₀ hC]
    exact (metric_le_trace_mul hp h₀ e hz v).trans
      (mul_le_mul_of_nonneg_right hl (hp e z hz v hv).le)
  · exact (metric_le_trace_mul h₀ hp e hz v).trans
      (mul_le_mul_of_nonneg_right hu (h₀ e z hz v hv).le)

/-- The limiting class already has a strictly positive representative
if the scalar curvature is uniformly bounded above on the whole cylinder.
The representative is taken at a time strictly below T and corrected by
the remaining interval times the fixed negative Ricci form. -/
theorem endpoint_kahler_of_scalar_upper (hw : IsKahlerRicciFlow w₀ w T) (h₀ : IsKahler w₀)
    (hT : 0 < T) {A : ℝ} (hA : ∀ t (ht : t ∈ Ico 0 T), ∀ x : X,
      scalarCurvature (w t) (hw.2.2.choose t ht) x ≤ A) :
    classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀ ∈ kahlerCone n X := by
  obtain ⟨C,hC,hbound⟩ := local_metric_of_scalar_upper h₀ hT A
  have hl := hbound w hw univ (fun x _ t ht ↦ hA t ht x)
  let Ω := kahlerVolume w₀ h₀
  let χ := -ricciVolume Ω
  have hnear := eventually_kahler_variation (h₀.smul (inv_pos.mpr hC)) χ
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hd, hδ, hk⟩ := (hpos.and (((eventually_lt_nhds hT).and hnear).filter_mono
    nhdsWithin_le_nhds)).exists
  have ht : T - δ ∈ Ico (0 : ℝ) T := ⟨(sub_pos.mpr hδ).le, sub_lt_self T hd⟩
  refine ⟨w (T-δ) + δ • χ, ?_, ?_⟩
  · intro e z hz v hv
    have h := hk e z hz v hv
    have hlo := (hl _ ht e z hz (mem_univ _) v).1
    exact h.trans_le (add_le_add_left hlo ((δ • χ).val e z ![v, Complex.I • v]))
  · rw [map_add, hw.class_eq h₀ ht, map_smul]
    have he : classOf n X χ = -((2 * Real.pi) • firstChernClass w₀ h₀) := by
      unfold χ
      rw [← neg_one_smul ℝ (ricciVolume Ω), map_smul, neg_one_smul, ricciVolume_class h₀ Ω]
    rw [he]
    module

end KAWA
