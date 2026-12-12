module

public import LeanWorkspace.KAWA.MaclaurinBounds

/-! # Maclaurin's inequalities under the matrix hypotheses of KAWA Lemma 5.18 -/

public section

namespace KAWA

open scoped ComplexOrder

/-- The Maclaurin chain on p. 63, including the bounds at both ends. Taking
any two ordered indices gives every pair in the chain, including equality
when the indices coincide. -/
theorem eigenvalues_maclaurin_chain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (ht : A.trace ≤ (↑((n : ℝ) + ε) : ℂ)) (hd : (↑((1 : ℝ) - ε) : ℂ) ≤ A.det)
    (k l : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hln : l ≤ n) :
    let S := normalizedESymm hA.isHermitian.eigenvalues
    1 - ε ≤ S l (hk.trans_le hkl) hln ^ (l : ℝ)⁻¹ ∧
    S l (hk.trans_le hkl) hln ^ (l : ℝ)⁻¹ ≤ S k hk (hkl.trans hln) ^ (k : ℝ)⁻¹ ∧
    S k hk (hkl.trans hln) ^ (k : ℝ)⁻¹ ≤ 1 + ε / n := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum] at ht
  rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod] at hd
  have hx : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i := fun i ↦ (hA.eigenvalues_pos i).le
  have h (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :=
    normalizedESymm_root_bounds _ hx ε hε hε' ((RCLike.ofReal_le_ofReal (K := ℂ)).mp ht)
      ((RCLike.ofReal_le_ofReal (K := ℂ)).mp hd) hj hjn
  exact ⟨(h l (hk.trans_le hkl) hln).1, normalizedESymm_root_antitone _ hx hk hkl hln,
    (h k hk (hkl.trans hln)).2⟩

/-- Under the hypotheses of Lemma 5.18 in dimension at least two, the
Maclaurin chain and the error estimate for the first two polynomials
hold with a common choice of constant independent of the matrix and ε. -/
theorem maclaurin_estimate (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef),
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      A.trace ≤ (↑((n : ℝ) + ε) : ℂ) → (↑((1 : ℝ) - ε) : ℂ) ≤ A.det →
      let S := normalizedESymm hA.isHermitian.eigenvalues
      (∀ (k l : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hln : l ≤ n),
        1 - ε ≤ S l (hk.trans_le hkl) hln ^ (l : ℝ)⁻¹ ∧
        S l (hk.trans_le hkl) hln ^ (l : ℝ)⁻¹ ≤ S k hk (hkl.trans hln) ^ (k : ℝ)⁻¹ ∧
        S k hk (hkl.trans hln) ^ (k : ℝ)⁻¹ ≤ 1 + ε / n) ∧
      |S 1 (by decide) (by omega) - 1| + |S 2 (by decide) hn - 1| ≤ C * ε := by
  refine ⟨3, by norm_num, ?_⟩
  intro A hA ε hε hε' ht hd
  exact ⟨eigenvalues_maclaurin_chain A hA ε hε hε' ht hd,
    eigenvalues_normalizedESymm_error hn A hA ε hε hε' ht hd⟩

end KAWA
