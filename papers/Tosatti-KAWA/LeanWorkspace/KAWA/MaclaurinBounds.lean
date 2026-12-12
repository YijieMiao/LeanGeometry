module

public import LeanWorkspace.KAWA.Maclaurin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Maclaurin argument in KAWA Lemma 5.18

Here the chain of normalized means is bounded using the trace and
determinant. In particular its first two terms give quantitative control
of the Hilbert–Schmidt norm.
-/

public section

namespace KAWA

open scoped ComplexOrder Matrix.Norms.Frobenius

section Spectrum

variable {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
  (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
  (ht : ∑ i, x i ≤ (n : ℝ) + ε) (hd : 1 - ε ≤ ∏ i, x i)

include hx hε hε' ht hd

/-- Both endpoint bounds of the Maclaurin chain, applied to any intermediate mean. -/
theorem normalizedESymm_root_bounds {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    1 - ε ≤ normalizedESymm x k hk hkn ^ (k : ℝ)⁻¹ ∧
    normalizedESymm x k hk hkn ^ (k : ℝ)⁻¹ ≤ 1 + ε / n := by
  have hn := hk.trans_le hkn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · refine le_trans ?_ (normalizedESymm_root_antitone x hx hk hkn le_rfl)
    rw [normalizedESymm_top]
    calc
      1 - ε = (1 - ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - ε) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hε') (sub_le_self _ hε.le)
          (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn))
      _ ≤ _ := Real.rpow_le_rpow (sub_nonneg.mpr hε'.le) hd (inv_nonneg.mpr hn'.le)
  · refine (normalizedESymm_root_antitone x hx Nat.one_pos hk hkn).trans ?_
    rw [Nat.cast_one, inv_one, Real.rpow_one, normalizedESymm_one]
    simpa only [add_div, div_self hn'.ne'] using div_le_div_of_nonneg_right ht hn'.le

/-- Separate errors of the first two normalized elementary symmetric polynomials. -/
theorem normalizedESymm_first_two_bounds (hn : 2 ≤ n) :
    |normalizedESymm x 1 (by decide) (by omega) - 1| ≤ ε ∧
    |normalizedESymm x 2 (by decide) hn - 1| ≤ 2 * ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := div_le_div_of_nonneg_left hε.le (by norm_num) hn'
  have h₁ := normalizedESymm_root_bounds x hx ε hε hε' ht hd Nat.one_pos (by omega)
  rw [Nat.cast_one, inv_one, Real.rpow_one] at h₁
  have h₂ := normalizedESymm_root_bounds x hx ε hε hε' ht hd (by decide) hn
  have h₂' := normalizedESymm_nonneg x hx (by decide) hn
  have hlo := pow_le_pow_left₀ (sub_nonneg.mpr hε'.le) h₂.1 2
  have hup := pow_le_pow_left₀ (Real.rpow_nonneg h₂' _)
    (h₂.2.trans (add_le_add_right he 1)) 2
  rw [Real.rpow_inv_natCast_pow h₂' (by decide : (2 : ℕ) ≠ 0)] at hlo hup
  constructor
  · exact abs_le.mpr ⟨by linarith only [h₁.1], by linarith only [h₁.2, he, hε]⟩
  · exact abs_le.mpr ⟨by linarith only [hlo, sq_nonneg ε],
      by linarith only [hup, mul_nonneg hε.le (sub_nonneg.mpr hε'.le), hε]⟩

end Spectrum

section Matrix

variable {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
  (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
  (ht : A.trace ≤ (↑((n : ℝ) + ε) : ℂ)) (hd : (↑((1 : ℝ) - ε) : ℂ) ≤ A.det)

include hε hε' ht hd

private theorem eigenvalue_bounds :
    |normalizedESymm hA.isHermitian.eigenvalues 1 (by decide) (by omega) - 1| ≤ ε ∧
    |normalizedESymm hA.isHermitian.eigenvalues 2 (by decide) hn - 1| ≤ 2 * ε := by
  apply normalizedESymm_first_two_bounds _ (fun i ↦ (hA.eigenvalues_pos i).le) ε hε hε' _ _ hn
  · rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum] at ht
    exact (RCLike.ofReal_le_ofReal (K := ℂ)).mp ht
  · rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod] at hd
    exact (RCLike.ofReal_le_ofReal (K := ℂ)).mp hd

/-- The bound for `|S₁ - 1| + |S₂ - 1|` on p. 63 with the uniform constant three. -/
theorem eigenvalues_normalizedESymm_error :
    |normalizedESymm hA.isHermitian.eigenvalues 1 (by decide) (by omega) - 1| +
    |normalizedESymm hA.isHermitian.eigenvalues 2 (by decide) hn - 1| ≤ 3 * ε := by
  obtain ⟨h₁, h₂⟩ := eigenvalue_bounds hn A hA ε hε hε' ht hd
  linarith only [h₁, h₂]

include hn hA in
/-- The final estimate of Lemma 5.18 in the nontrivial case, via its Maclaurin proof. -/
theorem frobenius_sub_one_sq_le_of_maclaurin :
    ‖A - 1‖ ^ 2 ≤ 5 * (n : ℝ) ^ 2 * ε := by
  obtain ⟨h₁, h₂⟩ := eigenvalue_bounds hn A hA ε hε hε' ht hd
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at hsq
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ (n : ℝ) * (n - 1 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn'.le)
  have he : ε ^ 2 ≤ ε := by linarith only [mul_nonneg hε.le (sub_nonneg.mpr hε'.le)]
  rw [frobenius_sub_one_sq_eq_normalizedESymm hn A hA.isHermitian]
  linarith only [mul_le_mul_of_nonneg_left (hsq.trans he) (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hnn,
    mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hnn, mul_nonneg (Nat.cast_nonneg n) hε.le]

end Matrix

end KAWA
