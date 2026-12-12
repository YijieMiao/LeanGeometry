module

public import LeanWorkspace.KAWA.SingularComparison
public import LeanWorkspace.KAWA.FiniteTime
public import LeanWorkspace.KAWA.SpeedVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # KAWA Lemma 4.10, including the extended density bound -/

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

private theorem lower_from_comparison {a b y B δ : ℝ} (hd : 0 < δ) (ha : δ ≤ a)
    (hy : y ≤ 0) (h : y - B ≤ a * b) :
    (max 1 B / δ) * y - max 1 B / δ ≤ b := by
  have h₁ : 1 ≤ max 1 B := le_max_left _ _
  have h₂ : max 1 B * y - max 1 B ≤ y - B := by
    linarith only [mul_le_mul_of_nonpos_right h₁ hy, le_max_right (1 : ℝ) B]
  rw [div_mul_eq_mul_div, ← sub_div]
  apply (div_le_iff₀ hd).mpr
  rcases le_total b 0 with hb | hb
  · exact h₂.trans (h.trans (by rw [mul_comm b]; exact mul_le_mul_of_nonpos_right ha hb))
  · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h₁) hy).trans
      (zero_le_one.trans h₁))).trans (mul_nonneg hb hd.le)

/-- The constants are chosen before the solution. The pole set may be arbitrary. -/
theorem singular_speed_lower (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlow w₀ w T →
      ∀ t ∈ Ico 0 T, ∀ x : X, 0 < u x → C * Real.log (u x) - C ≤ kahlerLog (w t) Ω x := by
  obtain ⟨δ,hd,h⟩ := barrier_hessian_stable (U := {x | 0 < u x}) h₀ hε hbar
  have hs := h (T+δ) ⟨by linarith only [hd],le_rfl⟩
  obtain ⟨M,_,hm⟩ := singular_speed_comparison hT h₀ Ω hχ hu hn hb hreg (half_pos hε) hs
  obtain ⟨B,_,hφ⟩ := finite_time_upper h₀ Ω hT
  refine ⟨max 1 (M+B+(n : ℝ)*T) / δ, div_pos (zero_lt_one.trans_le (le_max_left _ _)) hd,?_⟩
  intro w hw t ht x hx
  have h₁ := (hφ w hw _ (flowPotential_zero hw.1 hw.2.2.choose Ω hT)
    (fun _ ha ↦ flowPotential_deriv hw.1 hw.2.2.choose Ω ha) t ht x).1
  refine lower_from_comparison hd (a := T+δ-t) (by linarith only [ht.2])
    (Real.log_nonpos hx.le (hb x)) ?_
  linarith only [hm w hw t ht x hx,h₁,mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg (α := ℝ) n)]

/-- Both forms of the estimate with one constant. At u = 0 the right hand
side of the speed lower bound is minus infinity, and the density bound is zero. -/
theorem singular_speed_volume (hT : 0 < T) (h₀ : IsKahler w₀) (Ω : PositiveVolume n X) (hχ : ricciVolume Ω = -χ)
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ 1)
    (hreg : ∀ x, 0 < u x → ContMDiffAt 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ u) x)
    (hε : 0 < ε)
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → 0 < u (e.val.symm z) →
      ε • metricMatrix w₀ e z ≤ metricMatrix (w₀ + T • χ) e z +
        leviMatrix (fderiv ℝ (fderiv ℝ ((Real.log ∘ u) ∘ e.val.symm)) z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      ∀ t (ht : t ∈ Ico 0 T),
        (∀ x : X, 0 < u x → C * Real.log (u x) - C ≤
          derivWithin (fun s ↦ flowPotential hw.1 hw.2.2.choose Ω s x) (Ico 0 T) t) ∧
        ∀ (e : Chart n X) z, z ∈ e.val.target →
          C⁻¹ * u (e.val.symm z) ^ C * (kahlerVolume w₀ h₀).density e z ≤
            (kahlerVolume (w t) (hw.2.2.choose t ht)).density e z := by
  obtain ⟨A,hA,h⟩ := singular_speed_lower hT h₀ Ω hχ hu hn hb hreg hε hbar
  obtain ⟨C,hC,hv⟩ := speed_volume_constants h₀ Ω hA
  refine ⟨C,hA.trans_le hC,?_⟩
  intro w hw t ht
  constructor
  · intro x hx
    rw [(flowPotential_deriv hw.1 hw.2.2.choose Ω ht x).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
    exact (sub_le_sub (mul_le_mul_of_nonpos_right hC (Real.log_nonpos hx.le (hb x))) hC).trans
      (h w hw t ht x hx)
  · intro e z hz
    exact (hv _ (hw.2.2.choose t ht) e z hz _ (hn _) (hb _)).1 (h w hw t ht _)

end KAWA
