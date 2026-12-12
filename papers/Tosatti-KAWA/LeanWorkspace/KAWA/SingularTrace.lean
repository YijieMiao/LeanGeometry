module

public import LeanWorkspace.KAWA.SingularSpeed
public import LeanWorkspace.KAWA.TraceEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # KAWA Lemma 4.11. The weighted form makes sense even on the polar locus. -/

public section
namespace KAWA
open Set Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w₀ b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ}

open scoped ComplexOrder MatrixOrder
variable {χ : ↥(closedForms n X)} {ε S : ℝ} {u : X → ℝ}

private theorem weight_bound {a r C : ℝ} (ha : 0 < a) (hr : 0 < r) (hC : 0 < C)
    (h : Real.log a + C * Real.log r ≤ Real.log C) :
    r ^ C * a ≤ C ∧ (0 < r → a ≤ C * Real.exp (-C * Real.log r)) := by
  constructor
  · rw [Real.rpow_def_of_pos hr, ← Real.exp_log ha, ← Real.exp_add]
    apply (Real.le_log_iff_exp_le hC).mp
    linarith only [h]
  · intro _
    rw [← Real.exp_log hC, ← Real.exp_add]
    apply (Real.log_le_iff_le_exp ha).mp
    rw [Real.exp_log hC]
    linarith only [h]

theorem singular_trace_bound (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ t ∈ Ico 0 T, ∀ x : X, u x ^ C * metricTrace h₀ (w t) x ≤ C ∧
        (0 < u x → metricTrace h₀ (w t) x ≤ C * Real.exp (-C * Real.log (u x))) := by
  by_cases hz : n = 0
  · subst n
    refine ⟨1,one_pos,?_⟩
    intro w hw t ht x
    let e : Chart 0 X := ⟨chartAt V(0) x, chart_mem_atlas _ _⟩
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have h := congrArg Complex.re (metricTrace_apply h₀ (w t) e (e.val.map_source hx))
    rw [e.val.left_inv hx, Complex.ofReal_re] at h
    rw [h]
    simp [Matrix.trace, (Real.exp_pos _).le]
  let : NeZero n := ⟨hz⟩
  obtain ⟨A,hA,ha⟩ := singular_speed_lower hT h₀ Ω hχ hu hn hb hreg hε hbar
  obtain ⟨B,_,hφ⟩ := finite_time_upper h₀ Ω hT
  obtain ⟨D,hD,hd⟩ := log_trace_heat h₀
  let L := Real.log n + D * (T*A + B + (n : ℝ)*T)
  let C := max (Real.exp L) (D*T*A)
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hL : L ≤ Real.log C := (Real.le_log_iff_exp_le hC).mpr (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro w hw t ht x
  rcases (hn x).eq_or_lt with he | hx
  · rw [← he,Real.zero_rpow hC.ne',zero_mul]
    exact ⟨hC.le,fun h ↦ (lt_irrefl 0 h).elim⟩
  have hx' := Real.log_nonpos hx.le (hb x)
  have h₁ := (hφ w hw _ (flowPotential_zero hw.1 hw.2.2.choose Ω hT)
    (fun _ hs ↦ flowPotential_deriv hw.1 hw.2.2.choose Ω hs) t ht x).1
  have h₂ := trace_barrier hw h₀ Ω hχ D (hd T w hw) ht x
  have h₃ : T * (A * Real.log (u x) - A) ≤ t * kahlerLog (w t) Ω x :=
    (mul_le_mul_of_nonpos_right ht.2.le
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hA.le hx').trans hA.le))).trans
        (mul_le_mul_of_nonneg_left (ha w hw t ht x hx) ht.1)
  have h₄ : D*T*A ≤ C := le_max_right _ _
  apply weight_bound (metricTrace_pos h₀ (hw.2.2.choose t ht) x) hx hC
  apply le_trans _ hL
  unfold L
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left h₃ hD,
    mul_le_mul_of_nonpos_right h₄ hx',mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg (α := ℝ) n)) hD]

end KAWA
