module

public import ProductCrossInversion
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Vanishing of closed mixed forms on the product of two projective lines

KAWA Example 3.15. On a fixed horizontal line the first mixed entry is
entire and tends to zero at infinity. Liouville gives zero, and reality
then determines the remaining mixed entry.
-/

public section
noncomputable section
namespace KAWA.SphereProduct
open Filter Set Complex Matrix
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology
local notation "P" => OnePoint ℂ
local notation "S" => (OnePoint ℂ × OnePoint ℂ)
local notation "V" => (Fin 2 → ℂ)
local notation "U" => (Fin 1 → ℂ)
set_option maxHeartbeats 1000000

theorem cross_tendsto (a : ↥(closedForms 2 S)) (e : Chart 2 S) (y : ℂ) :
    Tendsto (fun x : ℂ ↦ metricMatrix a e ![x,y] 1 0) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨f,hf⟩ := cross_inversion a e
  have ht : Tendsto (fun x : ℂ ↦ x⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hc : Continuous (fun z : ℂ ↦ ![z,y]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hz : ![(0 : ℂ),y] ∈ f.val.target := by rw [target_eq]; exact mem_univ _
  have hl := (metricMatrix_entry_smooth a f hz 1 0).continuousAt
  have H := (hl.tendsto.comp (hc.continuousAt.tendsto.comp ht)).mul ((ht.pow 2).neg)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero] at H
  refine H.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with x hx
  simpa only [Function.comp_apply,inv_pow] using (hf x y hx).symm

theorem cross_zero {a : ↥(closedForms 2 S)} (e : Chart 2 S)
    (h : ∀ z, metricMatrix a e z 0 0 = 0) (z : V) : metricMatrix a e z 1 0 = 0 := by
  have he := (cross_entire e h (z 1)).apply_eq_of_tendsto_cocompact
    (z 0) (cross_tendsto a e (z 1))
  have hv : ![z 0,z 1] = z := by
    funext i
    fin_cases i <;> rfl
  rwa [hv] at he

/-- A closed real (1,1) form on the product with zero diagonal entries in the
product atlas vanishes. This excludes any extra mixed term once the diagonal
potentials have been removed. -/
theorem zero_of_diag (a : ↥(closedForms 2 S))
    (h : ∀ (e : Chart 2 S) z (i : Fin 2), metricMatrix a e z i i = 0) : a = 0 := by
  apply Subtype.ext
  funext e z
  have hz : z ∈ e.val.target := by rw [target_eq]; exact mem_univ _
  have h₁ := cross_zero (a := a) e (fun w ↦ h e w 0) z
  have h₂ : metricMatrix a e z 0 1 = 0 := by
    rw [← (metricMatrix_isHermitian a e hz).apply 0 1,h₁,star_zero]
  have ha : metricMatrix a e z = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h e z 0
    · exact h₂
    · exact h₁
    · exact h e z 1
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv,metricMatrix_eval a e hz,ha,Matrix.zero_mulVec,dotProduct_zero]
  change 2 * (0 : ℂ).im = 0
  simp

end KAWA.SphereProduct
