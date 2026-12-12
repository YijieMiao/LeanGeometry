module

public import LeanWorkspace.KAWA.FlowBound
import Mathlib.Tactic.Linarith

/-!
# Two choices of a comparison time for KAWA Lemma 3.8

The affine background is positive for some negative parameter r by
openness at time zero. The actual solution is used only for t ≥ 0.
-/

public section
namespace KAWA
open Set Filter
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
variable [IsManifold 𝓘(ℂ, V(n)) ω X]
variable [T2Space X] [CompactSpace X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℝ), ℝ⟯
variable {T : ℝ} {w : ℝ → ↥(closedForms n X)} {w₀ χ : ↥(closedForms n X)}


theorem negative_background_time (h₀ : IsKahler w₀) (χ : ↥(closedForms n X)) :
    ∃ r : ℝ, r < 0 ∧ IsKahler (w₀ + r • χ) := by
  let := moduleTopology ℝ ↥(closedForms n X)
  let : ContinuousAdd ↥(closedForms n X) := ModuleTopology.continuousAdd ℝ ↥(closedForms n X)
  let : ContinuousSMul ℝ ↥(closedForms n X) := ModuleTopology.continuousSMul ℝ ↥(closedForms n X)
  have hc : Continuous (fun r : ℝ ↦ w₀ + r • χ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), IsKahler (w₀ + r • χ) :=
    (hc.tendsto 0).eventually ((isOpen_IsKahler n X).eventually_mem
      (by change IsKahler (w₀ + (0 : ℝ) • χ); rwa [zero_smul, add_zero]))
  exact ((show ∀ᶠ r : ℝ in 𝓝[<] (0 : ℝ), r < 0 from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

theorem speed_bound_of_barriers {r S M N A b y t : ℝ} (hr : r < 0) (hS : T < S)
    (ht : t ∈ Ico 0 T) (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 < A) (hb : b ≤ A)
    (hl : -((S - t) * y + b) ≤ M) (hu : -((r - t) * y + b) ≤ N) :
    |y| ≤ max ((M + A) / (S - T)) ((N + A) / (-r)) := by
  rw [abs_le]
  constructor
  · apply neg_le.mpr
    apply le_max_of_le_left
    apply (le_div_iff₀ (sub_pos.mpr hS)).mpr
    rcases le_total 0 y with hy | hy
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (sub_pos.mpr hS).le)
        (add_nonneg hM hA.le)
    · nlinarith only [hl, hb, mul_nonneg (sub_pos.mpr ht.2).le (neg_nonneg.mpr hy)]
  · apply le_max_of_le_right
    apply (le_div_iff₀ (neg_pos.mpr hr)).mpr
    rcases le_total y 0 with hy | hy
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (neg_nonneg.mpr hr.le)) (add_nonneg hN hA.le)
    · nlinarith only [hu, hb, mul_nonneg ht.1 hy]

end KAWA
