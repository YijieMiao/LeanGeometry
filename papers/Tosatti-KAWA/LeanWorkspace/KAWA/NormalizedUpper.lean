module

public import LeanWorkspace.KAWA.NormalizedPotential
public import LeanWorkspace.KAWA.SpeedBarrier
public import LeanWorkspace.KAWA.ParabolicComparison
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # KAWA (5.4), an upper bound for the normalized potential on the half-line -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Joint continuity also holds on the initial slice of the half-open cylinder. -/
theorem SmoothScalarFamily.continuousOn {f : X × ℝ → ℝ} {T : ℝ}
    (hf : SmoothScalarFamily (n := n) f T) : ContinuousOn f (univ ×ˢ Ico 0 T) := by
  rintro ⟨x,t⟩ hp
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  let j := fun p : X × ℝ ↦ (p.2, e.val p.1)
  have hj : ContinuousAt j (x,t) :=
    continuous_snd.continuousAt.prodMk ((e.val.continuousAt hx).comp continuous_fst.continuousAt)
  have hu : ∀ᶠ p in 𝓝[univ ×ˢ Ico 0 T] (x,t), p.1 ∈ e.val.source :=
    (continuous_fst.continuousAt.continuousWithinAt).eventually
      (e.val.open_source.eventually_mem hx)
  have hm : Tendsto j (𝓝[univ ×ˢ Ico 0 T] (x,t)) (𝓝[Ico 0 T ×ˢ e.val.target] (j (x,t))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.continuousWithinAt, ?_⟩
    filter_upwards [hu, self_mem_nhdsWithin] with p hy ht
    exact ⟨ht.2, e.val.map_source hy⟩
  have h := (hf e).continuousOn (j (x,t)) ⟨hp.2, e.val.map_source hx⟩
  have hc : ContinuousWithinAt (fun p : X × ℝ ↦ f (e.val.symm (e.val p.1), p.2))
      (univ ×ˢ Ico 0 T) (x,t) := h.tendsto.comp hm
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  exact hu.mono fun p hy ↦ by simp only [e.val.left_inv hy]

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- Both endpoints have the same strict upper bound even when χ is indefinite. -/
private theorem normalized_background_domination {w₀ : ↥(closedForms n X)}
    (h₀ : IsKahler w₀) (χ : ↥(closedForms n X)) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 ≤ t →
      IsKahler (A • w₀ - (Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ)) := by
  obtain ⟨r,hr,h⟩ := negative_background_time h₀ χ
  have ha : 0 < (-r)⁻¹ := inv_pos.mpr (neg_pos.mpr hr)
  let A := (-r)⁻¹ + 1
  have h₁ : IsKahler (A • w₀ - w₀) := by
    rw [show A • w₀ - w₀ = (-r)⁻¹ • w₀ by unfold A; module]
    exact h₀.smul ha
  have h₂ : IsKahler (A • w₀ - χ) := by
    have he : (-r)⁻¹ * r = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ hr.ne]
    have hh := (h.smul ha).add h₀
    rw [smul_add, smul_smul, he] at hh
    convert hh using 1
    unfold A
    module
  refine ⟨A, add_pos ha one_pos, ?_⟩
  intro t ht
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  convert h₁.convex h₂ (Real.exp_pos (-t)).le hle using 1
  module

private theorem normalized_log_le_at_max {a b : ↥(closedForms n X)} {φ : FunR}
    (hp : IsKahler (a + ddC n X φ)) (hb : IsKahler (b - a))
    (Ω : PositiveVolume n X) {x : X} (hx : ∀ y, φ y ≤ φ x) :
    kahlerLog (a + ddC n X φ) Ω x ≤ kahlerLog b Ω x := by
  let e : Chart n X := ⟨chartAt V(n) x, chart_mem_atlas _ _⟩
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hmax : IsLocalMax (⇑φ) x := Eventually.of_forall hx
  have hm : metricMatrix (ddC n X φ) e (e.val x) ≤ 0 := by
    rw [metricMatrix_ddC φ e hz]
    exact (smooth_maximum φ.contMDiff hmax).1
  have hle : metricMatrix (a + ddC n X φ) e (e.val x) ≤ metricMatrix b e (e.val x) := by
    have h := (metricMatrix_posDef hb e hz).posSemidef.nonneg
    rw [metricMatrix_add]
    refine (add_le_of_nonpos_right hm).trans ?_
    have he := metricMatrix_add (b - a) a e (e.val x)
    rw [show b - a + a = b by module] at he
    rw [he]
    exact le_add_of_nonneg_left h
  have hd := det_le_det_of_posDef (metricMatrix_posDef hp e hz) hle
  have hΩ := Ω.positive e _ hz
  exact Real.log_le_log (div_pos (mul_pos (factorial_pos_real n)
    (metricMatrix_det_pos hp e hz)) hΩ)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Complex.le_def.mp hd).1 (factorial_pos_real n).le) hΩ.le)

/-- The constant in (5.4) is fixed before the solution, time and point.
The reference forms need not be positive. -/
theorem normalized_potential_upper (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) (h₀ : IsKahler w₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, φ t x ≤ C := by
  obtain ⟨A,hA,hdom⟩ := normalized_background_domination h₀ χ
  have hc : Continuous (fun x ↦ kahlerLog (A • w₀) Ω x) := by
    rw [kahlerLog_eq (h₀.smul hA) Ω]
    exact (volumeLogRatio (kahlerVolume _ (h₀.smul hA)) Ω).contMDiff.continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro w φ hi H t ht x
  obtain ⟨hs,he⟩ := H (t+1) (add_pos_of_nonneg_of_pos ht one_pos)
  have hsub : Icc 0 t ⊆ Ico 0 (t+1) := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt (lt_add_one t)⟩
  have hcont := hs.continuousOn.mono (prod_mono_right hsub)
  obtain ⟨⟨z,u⟩, hu, hm⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn
    ⟨(x,t), mem_univ x, ht, le_rfl⟩ hcont
  have hu' : u ∈ Icc 0 t := hu.2
  have hmax (y : X) (s : ℝ) (hs : s ∈ Icc 0 t) : φ s y ≤ φ u z :=
    hm (show (y,s) ∈ (univ : Set X) ×ˢ Icc 0 t from ⟨mem_univ y, hs⟩)
  refine (hmax x t ⟨ht, le_rfl⟩).trans ?_
  rcases hu'.1.eq_or_lt with hzero | hpos
  · rw [← hzero, hi]
    exact zero_le_one.trans (le_max_right _ _)
  obtain ⟨heq,hp,hd⟩ := he u (hsub hu')
  have hder := (hd z).hasDerivAt (Ico_mem_nhds hpos (hsub hu').2)
  have hnonneg := left_deriv_nonneg_at_max hpos hder.hasDerivWithinAt
    (fun s h ↦ hmax z s ⟨h.1, h.2.trans hu'.2⟩)
  refine (sub_nonneg.mp hnonneg).trans ?_
  rw [heq] at hp ⊢
  have hle := normalized_log_le_at_max hp (hdom u hu'.1) Ω (fun y ↦ hmax y u hu')
  exact hle.trans (((le_abs_self _).trans (by simpa using hM z (mem_univ z))).trans
    (le_max_left _ _))

end KAWA
