module

public import LeanWorkspace.KAWA.Lemma518
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matrix estimates in Corollary 3.10 and the applications of Lemma 5.18 -/

public section

namespace KAWA
open Finset Filter
open scoped ComplexOrder Matrix.Norms.Frobenius Topology

/-- The individual lower bound in the proof of Corollary 3.10. -/
theorem eigenvalue_lower_bound (n : ℕ) (x : Fin n → ℝ) (M m : ℝ)
    (hM : 0 < M) (_hm : 0 < m) (hx : ∀ i, 0 < x i) (hu : ∀ i, x i ≤ M)
    (hd : m ≤ ∏ i, x i) (j : Fin n) : m / M ^ (n - 1) ≤ x j := by
  apply (div_le_iff₀ (pow_pos hM _)).mpr
  refine hd.trans ?_
  rw [← mul_prod_erase univ x (mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hx j).le
  calc
    _ ≤ ∏ _i ∈ univ.erase j, M := prod_le_prod₀ (fun i _ => (hx i).le) (fun i _ => hu i)
    _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

/-- No ordering of the eigenvalues and no a priori bound on their minimum are needed. -/
theorem spectrum_bounds (n : ℕ) (M m : ℝ) (hM : 0 < M) (hm : 0 < m)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.PosDef)
    (ht : B.trace ≤ Complex.ofReal M) (hd : Complex.ofReal m ≤ B.det) :
    ∀ i, m / M ^ (n - 1) ≤ hB.isHermitian.eigenvalues i ∧ hB.isHermitian.eigenvalues i ≤ M := by
  rw [hB.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum] at ht
  rw [hB.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod] at hd
  have hu (j) : hB.isHermitian.eigenvalues j ≤ M :=
    (single_le_sum (f := hB.isHermitian.eigenvalues) (fun i _ => (hB.eigenvalues_pos i).le)
      (mem_univ j)).trans ((RCLike.ofReal_le_ofReal (K := ℂ)).mp ht)
  exact fun i => ⟨eigenvalue_lower_bound n _ M m hM hm hB.eigenvalues_pos hu
    ((RCLike.ofReal_le_ofReal (K := ℂ)).mp hd) i, hu i⟩

/-- The common large-time threshold and constant apply simultaneously at every point.
For restrictions to a fibre the dimension d is the dimension of the fibre. -/
theorem exponential_matrix_convergence (d : ℕ) (K η : ℝ) (hK : 0 < K) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ B : Matrix (Fin d) (Fin d) ℂ, B.PosDef →
      B.trace ≤ Complex.ofReal (d + K * Real.exp (-η*t) : ℝ) →
      Complex.ofReal (1 - K * Real.exp (-η*t)) ≤ B.det →
      ‖B - 1‖ ≤ C * Real.exp (-(η/2)*t) := by
  obtain ⟨D, hD, bound⟩ := hilbertSchmidt_estimate d
  refine ⟨Real.sqrt (D * K), by positivity, ?_⟩
  have lim : Tendsto (fun t : ℝ => K * Real.exp (-η * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hη))).const_mul K
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with t ht
  intro B hB tr det
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have H := bound B hB (K * Real.exp (-η*t)) (by positivity) ht tr det
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
      show -(η/2)*t + -(η/2)*t = -η*t by ring, mul_assoc]
  exact H

end KAWA
