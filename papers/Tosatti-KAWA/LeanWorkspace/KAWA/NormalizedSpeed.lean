module

public import LeanWorkspace.KAWA.UniformComparison
public import LeanWorkspace.KAWA.NormalizedUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Estimate (5.5) with a constant independent of the time window -/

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
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem decay_rate {r M A d p t : ℝ} (h1 : -1 < r) (hr : r < 0)
    (hM : 0 ≤ M) (hA : 0 < A) (ht : 0 ≤ t) (hp : p ≤ A)
    (h : (Real.exp t - 1 - r) * d ≤ M + (1+r) * (p + n * t)) :
    d ≤ ((M + A + n) / (-r)) * (1+t) * Real.exp (-t) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hnt := mul_nonneg hn ht
  have hd := mul_pos (neg_pos.mpr hr) (Real.exp_pos t)
  have hpos := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hM hA) hn
  by_cases h0 : d ≤ 0
  · exact h0.trans (mul_nonneg (mul_nonneg (div_pos hpos (neg_pos.mpr hr)).le
      (add_nonneg zero_le_one ht)) (Real.exp_pos _).le)
  have hmul : -r * Real.exp t ≤ Real.exp t - 1 - r := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+r by linarith)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht))]
  have hupper : (1+r) * (p + n * t) ≤ A + n * t :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hp _) (by linarith : 0 ≤ 1+r)).trans
      (mul_le_of_le_one_left (add_nonneg hA.le hnt) (by linarith))
  have he : ((M + A + n) / (-r)) * (1+t) * Real.exp (-t) =
      (M+A+n) * (1+t) / (-r * Real.exp t) := by
    rw [Real.exp_neg]
    field_simp
  rw [he,le_div_iff₀ hd,mul_comm d]
  refine (mul_le_mul_of_nonneg_right hmul (le_of_not_ge h0)).trans (h.trans ?_)
  nlinarith only [hupper,hn,mul_nonneg hM ht,mul_nonneg hA.le ht]

/-- The speed estimate of p. 40 includes the right derivative at zero. -/
theorem normalized_speed_upper (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (φ : ℝ → FunR), φ 0 = 0 →
      (∀ T : ℝ, 0 < T →
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ φ p.2 p.1) T ∧
        ∀ t ∈ Ico 0 T,
          w t = Real.exp (-t) • w₀ + (1 - Real.exp (-t)) • χ + ddC n X (φ t) ∧
          IsKahler (w t) ∧ ∀ x : X, HasDerivWithinAt (fun s ↦ φ s x)
            (kahlerLog (w t) Ω x - φ t x) (Ico 0 T) t) →
      ∀ T : ℝ, 0 < T → ∀ t ∈ Ico 0 T, ∀ x : X,
        derivWithin (fun s ↦ φ s x) (Ico 0 T) t ≤ C * (1 + t) * Real.exp (-t) := by
  obtain ⟨A,hA,ha⟩ := normalized_potential_upper w₀ χ Ω h₀
  obtain ⟨r,M,h1,hr,hM,hm⟩ := normalized_comparison h₀ Ω hχ
  refine ⟨(M+A+n) / (-r),div_pos
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hM hA) (Nat.cast_nonneg _))
    (neg_pos.mpr hr),?_⟩
  intro w φ hi h T hT t ht x
  have hw := (normalized_iff_potential (w := w) (w₀ := w₀) Ω hχ).mpr ⟨φ,hi,h⟩
  have hd := fun U hU s hs ↦ ((h U hU).2 s hs).2.2
  rw [(hd T hT t ht x).derivWithin (uniqueDiffOn_Ico _ _ t ht)]
  exact decay_rate h1 hr hM hA ht.1 (ha w φ hi h t ht.1 x) (hm w hw φ hi hd t ht.1 x)

end KAWA
