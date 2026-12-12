module

public import LeanWorkspace.KAWA.NormalizedMaximum
public import LeanWorkspace.KAWA.NormalizedLower
public import LeanWorkspace.KAWA.NormalizedReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! # Uniform weighted trace estimate (5.7)
A closed cylinder in the original time suffices. In normalized variables
the test quantity is log u − log(ωⁿ/Ω) + a log tr_{ω₀}ω. -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology ComplexOrder MatrixOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t ε : ℝ}
  {u : X → ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem weight_exp {a L y b : ℝ} (ha : 0 < a) (hy : y ≤ 0) (hb : 0 < b)
    (h : y + a * Real.log b ≤ L) :
    let C := max (Real.exp (L/a)) a⁻¹
    b ≤ C * Real.exp (-C * y) := by
  intro C
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hl := (Real.le_log_iff_exp_le hC).mpr (show Real.exp (L/a) ≤ C from le_max_left _ _)
  have hu : Real.log b ≤ L/a - a⁻¹ * y := by
    rw [inv_mul_eq_div,← sub_div,le_div_iff₀ ha]
    linarith
  apply (Real.log_le_log_iff hb (mul_pos hC (Real.exp_pos _))).mp
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,neg_mul,← sub_eq_add_neg]
  exact hu.trans (sub_le_sub hl (mul_le_mul_of_nonpos_right (le_max_right _ _) hy))

theorem normalized_weight_trace (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (hu : Continuous u) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, 0 < u x → metricTrace h₀ (w t) x ≤ C * Real.exp (-C * Real.log (u x)) := by
  by_cases hz : n = 0
  · subst n
    refine ⟨1,one_pos,?_⟩
    intro w hw t ht x _
    let e : Chart 0 X := ⟨chartAt V(0) x, chart_mem_atlas _ _⟩
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have h := congrArg Complex.re (metricTrace_apply h₀ (w t) e (e.val.map_source hx))
    rw [e.val.left_inv hx, Complex.ofReal_re] at h
    rw [h]
    simp [Matrix.trace, (Real.exp_pos _).le]
  let : NeZero n := ⟨hz⟩
  obtain ⟨a,R,ha,hR,hr⟩ := normalized_max_reverse h₀ Ω hχ hu hreg hε hbar
  obtain ⟨A,_,hl⟩ := normalized_weight_log_lower h₀ Ω hχ hu hn hb hreg hε hbar
  obtain ⟨B,_,hupp⟩ := normalized_log_upper h₀ Ω hχ
  obtain ⟨P,_,hp⟩ := normalized_reverse_trace h₀ Ω B R hR (Nat.pos_of_ne_zero hz)
  let M := max (Real.log n) P
  let L := A + a * M + B
  refine ⟨max (Real.exp (L/a)) a⁻¹, (Real.exp_pos _).trans_le (le_max_left _ _),?_⟩
  intro w hw t ht x hx
  let v := denormalizeFlow w
  let T := Real.exp t
  let b := T - 1
  have hb' : b ∈ Ico 0 T := ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht),sub_lt_self _ one_pos⟩
  have hv := denormalize_isFlow hw T (Real.exp_pos _) le_top
  let f := fun p : X × ℝ ↦ n * Real.log (1+p.2) - kahlerLog (v p.2) Ω p.1 +
    a * (Real.log (metricTrace h₀ (v p.2) p.1) - Real.log (1+p.2))
  have hc : ContinuousOn f (univ ×ˢ Icc 0 b) := by
    have hlog : ContinuousOn (fun p : X × ℝ ↦ Real.log (1 + p.2)) (univ ×ˢ Icc 0 b) :=
      (continuous_const.add continuous_snd).continuousOn.log fun _ h ↦
        (add_pos_of_pos_of_nonneg one_pos h.2.1).ne'
    have hsub : Icc 0 b ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hb'.2⟩
    have htr := (hv.1.continuousOn_metricTrace h₀).log
      (fun p h ↦ (metricTrace_pos h₀ (hv.2.2.choose _ h.2) p.1).ne')
    exact ((continuousOn_const.mul hlog).sub
      ((hv.1.continuousOn_kahlerLog hv.2.2.choose Ω).mono (prod_mono_right hsub))).add
        (continuousOn_const.mul ((htr.mono (prod_mono_right hsub)).sub hlog))
  obtain ⟨y,hy,s,hs,hm⟩ := exists_singular_max_on hu hc hx hb'.1
  have hmax := hm x hx b ⟨hb'.1,le_rfl⟩
  have hq := add_pos_of_pos_of_nonneg one_pos hs.1
  have htime : 0 ≤ Real.log (1+s) := Real.log_nonneg (by linarith [hs.1])
  have hvlog : kahlerLog (v s) Ω y =
      kahlerLog (w (Real.log (1+s))) Ω y + n * Real.log (1+s) := by
    have hk := (hw _ (by linarith : 0 < Real.log (1+s)+1)).2.2.choose _
      (show Real.log (1+s) ∈ Ico 0 (Real.log (1+s)+1) from ⟨htime,lt_add_one _⟩)
    exact kahlerLog_smul hk hq Ω y
  have htrace : Real.log (metricTrace h₀ (v s) y) - Real.log (1+s) ≤ M := by
    rcases hs.1.eq_or_lt with he|hpos
    · have hzero : v 0 = w₀ := hv.2.1
      rw [← he,hzero,metricTrace_self,add_zero,Real.log_one,sub_zero]
      exact le_max_left _ _
    have hrev := hr T v hv s ⟨hpos,hs.2.trans_lt hb'.2⟩ y hy
      (fun z hz r h ↦ hm z hz r ⟨h.1,h.2.trans hs.2⟩)
    exact (hp (v s) (hv.2.2.choose _ ⟨hs.1,hs.2.trans_lt hb'.2⟩) _ hq y hrev
      (by rw [hvlog,add_sub_cancel_right]; exact hupp w hw _ htime y)).trans (le_max_right _ _)
  have hlow := hl w hw _ htime y hy
  have hbound : Real.log (u x) + f (x,b) ≤ A + a * M := by
    apply hmax.trans
    unfold f
    linarith only [hlow,hvlog,mul_le_mul_of_nonneg_left htrace ha.le]
  have hk := (hw _ (by linarith : 0 < t+1)).2.2.choose t ⟨ht,lt_add_one _⟩
  apply weight_exp (L := L) ha (Real.log_nonpos hx.le (hb x)) (metricTrace_pos h₀ hk x)
  have he : v b = Real.exp t • w t := by
    unfold v b T denormalizeFlow
    rw [add_sub_cancel,Real.log_exp]
  have he' : metricTrace h₀ (v b) x = Real.exp t * metricTrace h₀ (w t) x := by
    rw [he,map_smul]
    rfl
  unfold f at hbound
  dsimp only at hbound
  rw [he',Real.log_mul (Real.exp_pos _).ne' (metricTrace_pos h₀ hk x).ne',he,
    kahlerLog_smul hk (Real.exp_pos _) Ω,show 1+b = Real.exp t from add_sub_cancel _ _] at hbound
  unfold L
  linarith only [hbound,hupp w hw t ht x]

theorem normalized_trace (h₀ : IsKahler w₀) (Ω : PositiveVolume n X)
    (hχ : ricciVolume Ω = -χ) (ψ : X → WithBot ℝ) (hψ : UpperSemicontinuous ψ)
    (hneg : ∀ x, ψ x ≤ 0)
    (hs : ∀ x, ψ x ≠ ⊥ → ContinuousAt ψ x ∧
      ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (ψ y).unbotD 0) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ψ (e.val.symm z) ≠ ⊥ →
      ε • metricMatrix w₀ e z ≤ metricMatrix χ e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((fun y ↦ (ψ y).unbotD 0) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsNormalizedFlow w₀ w →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ψ x ≠ ⊥ →
        metricTrace h₀ (w t) x ≤ C * Real.exp (-C * (ψ x).unbotD 0) := by
  have hshift : w₀ + (1 : ℝ) • (χ - w₀) = χ := by rw [one_smul]; abel
  obtain ⟨hu,hn,hb,hreg,H⟩ := singular_weight_data (w₀ := w₀) (χ := χ - w₀) (T := 1)
    (ε := ε) ψ hψ hneg hs (by rw [hshift]; exact hbar)
  rw [hshift] at H
  obtain ⟨C,hC,h⟩ := normalized_weight_trace h₀ Ω hχ hu hn hb hreg hε H
  refine ⟨C,hC,?_⟩
  intro w hw t ht x hx
  have hp := singularExp_pos_iff.mpr hx
  have he : (Real.log ((singularExp ∘ ψ) x) : WithBot ℝ) = ψ x := log_singularExp_of_pos hp
  have h' := h w hw t ht x hp
  rw [← he, WithBot.unbotD_coe]
  exact h'

end KAWA
