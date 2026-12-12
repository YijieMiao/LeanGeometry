module

public import KawaQin.Growth
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.EraseLead

/-! # The mixed-intersection criterion for a prescribed volume exponent

KAWA §6.2, pp. 78–79. We keep the canonical class unscaled, explicitly
tracking the 2π factor. Neither semiampleness nor the abundance conjecture
is assumed. This proves the volume part for the numerical exponent.
-/

public section
namespace KAWA
open Filter Asymptotics Polynomial
open scoped Manifold ContDiff

theorem VolumeGrowth.le_of_power_bounds {d k : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ t : ℝ, 0 ≤ t → A⁻¹ * (t+1)^d ≤ B * (t+1)^k) : d ≤ k := by
  by_contra! hkd
  have ht := mul_pos hA hB
  have hm := h _ ht.le
  rw [inv_mul_le_iff₀ hA, ← mul_assoc] at hm
  have hl := (pow_le_pow_right₀ (le_add_of_nonneg_left ht.le : 1 ≤ A*B+1) hkd).trans hm
  rw [pow_succ, mul_comm] at hl
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (lt_add_one (A*B))
    (pow_pos (add_pos ht one_pos) k))) hl

/-- The remainder also covers d=0, when it is identically zero. -/
private theorem remainder_atTop (p : ℝ[X]) :
    (fun t : ℝ ↦ p.eval t - p.leadingCoeff * t ^ p.natDegree) =O[atTop]
      (fun t ↦ t ^ ((p.natDegree : ℤ) - 1)) := by
  have he : (fun t : ℝ ↦ p.eval t - p.leadingCoeff * t ^ p.natDegree) = p.eraseLead.eval := by
    funext t
    apply sub_eq_iff_eq_add.mpr
    simpa only [eval_add, eval_mul, eval_C, eval_pow, eval_X] using
      congrArg (fun q : ℝ[X] ↦ q.eval t) p.eraseLead_add_C_mul_X_pow.symm
  rw [he]
  by_cases hz : p.eraseLead = 0
  · simp only [hz, eval_zero]
    exact isBigO_zero _ _
  have hp : p ≠ 0 := fun h ↦ hz (by simp [h])
  have hd := (natDegree_lt_iff_degree_lt hz).mpr
    ((degree_eraseLead_lt hp).trans_eq (degree_eq_natDegree hp))
  have h := isBigO_atTop_of_degree_le p.eraseLead ((X : ℝ[X]) ^ (p.natDegree-1))
    (by rw [degree_X_pow]; exact degree_le_of_natDegree_le p.eraseLead_natDegree_le)
  have hh : (p.natDegree : ℤ) - 1 = ((p.natDegree - 1 : ℕ) : ℤ) := by omega
  simpa only [hh, zpow_natCast, eval_pow, eval_X] using h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}

namespace IsKahlerRicciFlowOn

/-- For any immortal solution the upper bound at zero printed in (6.1)
cannot hold for any strictly positive exponent. -/
theorem no_positive_power_from_zero [Nonempty X] (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) {k : ℕ} (hk : 0 < k) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → topPowerIntegral h₀ (w t) ≤ C * t^k :=
  VolumeGrowth.not_upper_bound_at_zero (v := fun t ↦ topPowerIntegral h₀ (w t))
    (topPowerIntegral_pos_of_mem h₀ ⟨_,hw.kahler_at_time le_rfl ENNReal.ofReal_lt_top,rfl⟩) hk

/-- The exact asymptotic expansion with the unscaled canonical class.
The exponent is uniquely characterized by the corrected two-sided bounds. -/
theorem canonical_growth [Nonempty X] (hw : IsKahlerRicciFlowOn w₀ w ⊤)
    (h₀ : IsKahler w₀) (ha : classOf n X a = -firstChernClass w₀ h₀) :
    ∃ S : Finset (Fin n), 0 < mixedPowerIntegral h₀ a S ∧
      (∀ T : Finset (Fin n), S.card < T.card → mixedPowerIntegral h₀ a T = 0) ∧
      ((fun t : ℝ ↦ topPowerIntegral h₀ (w t) -
        (n.choose S.card : ℝ) * (2*Real.pi)^S.card * mixedPowerIntegral h₀ a S * t^S.card)
        =O[atTop] (fun t ↦ t ^ ((S.card : ℤ) - 1))) ∧
      ∀ k : ℕ, (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        C⁻¹ * (t+1)^k ≤ topPowerIntegral h₀ (w t) ∧
        topPowerIntegral h₀ (w t) ≤ C * (t+1)^k) ↔ k = S.card := by
  obtain ⟨q,hd,he⟩ := topPowerIntegral_polynomial h₀ w₀ a
  let p := q.comp (C (2*Real.pi) * Polynomial.X)
  have hπ : 0 < 2*Real.pi := mul_pos two_pos Real.pi_pos
  have he' (t : ℝ) (ht : 0 ≤ t) : topPowerIntegral h₀ (w t) = p.eval t := by
    simp only [p, eval_comp, eval_mul, eval_C, eval_X, he]
    apply topPowerIntegral_eq_of_class_eq
    rw [hw.class_eq h₀ ht ENNReal.ofReal_lt_top, map_add, map_smul, ha, smul_neg, sub_eq_add_neg]
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < p.eval t := by
    rw [← he' t ht]
    exact topPowerIntegral_pos_of_mem h₀ ⟨_,hw.kahler_at_time ht ENNReal.ofReal_lt_top,rfl⟩
  have hne : q ≠ 0 := fun hz ↦ by simpa [p,hz] using hp 0 le_rfl
  have hle : p.natDegree ≤ n := by
    unfold p
    rw [natDegree_comp, natDegree_C_mul_X _ hπ.ne', mul_one]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hne).mpr hd)
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show p.natDegree ≤ _ by simpa using hle)
  have hc (T : Finset (Fin n)) : p.coeff T.card =
      (n.choose T.card : ℝ) * (2*Real.pi)^T.card * mixedPowerIntegral h₀ a T := by
    unfold p
    rw [comp_C_mul_X_coeff, coeff_topPower_polynomial h₀ a hd he T, mul_right_comm]
  have hn (T : Finset (Fin n)) : 0 < (n.choose T.card : ℝ) * (2*Real.pi)^T.card :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by
      simpa only [Fintype.card_fin] using Finset.card_le_univ T))) (pow_pos hπ _)
  have hl : p.leadingCoeff = (n.choose S.card : ℝ) * (2*Real.pi)^S.card *
      mixedPowerIntegral h₀ a S := by rw [← hc S,hS]; rfl
  obtain ⟨hpos,A,hA,hbound⟩ := VolumeGrowth.positive_polynomial_bounds p hp
  rw [hl] at hpos
  refine ⟨S,pos_of_mul_pos_right hpos (hn S).le,?_,?_,?_⟩
  · intro T hT
    rw [hS] at hT
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hT
    rw [hc T] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hn T).ne'
  · rw [← hl,hS]
    apply (remainder_atTop p).congr' _ (EventuallyEq.rfl)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [he' t ht]
  · intro k
    rw [hS]
    constructor
    · rintro ⟨B,hB,hk⟩
      apply le_antisymm
      · apply VolumeGrowth.le_of_power_bounds hB hA
        intro t ht
        exact (hk t ht).1.trans ((he' t ht).trans_le (hbound t ht).2)
      · apply VolumeGrowth.le_of_power_bounds hA hB
        intro t ht
        exact (hbound t ht).1.trans ((he' t ht).symm.trans_le (hk t ht).2)
    · rintro rfl
      exact ⟨A,hA,fun t ht ↦ by rw [he' t ht]; exact hbound t ht⟩

end IsKahlerRicciFlowOn
end KAWA
