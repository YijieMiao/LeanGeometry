module

public import MRatio
public import LeanGeometry.Geometry.Kahler.MixedPolynomial
import LeanGeometry.Geometry.Kahler.VolumeMonotonicity
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The mixed intersection in the sharp Kähler ratio

For Tosatti, arXiv:1505.02124v3, Theorem 2.3, pp. 7–8, the denominator
is n times the integral with n−1 slots occupied by α and one by the Kähler
background. Reflection of the volume polynomial identifies that mixed
wedge integral even for a degenerate representative α.
-/

public section
noncomputable section
namespace KAWA.Mass
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {P : Polynomial ℝ} {S : Finset (Fin n)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

/-- The first variation is the actual mixed wedge integral with the factor n. -/
theorem derivative_eq_mixed [NeZero n] (hp : IsKahler p)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) (hS : S.card = n - 1) :
    P.derivative.eval 0 = (n : ℝ) * mixedPowerIntegral hp α S := by
  obtain ⟨Q, hd, hQ⟩ := topPowerIntegral_polynomial hp p α
  have hdeg : Q.natDegree ≤ n := by
    by_cases h : Q = 0
    · simp only [h, Polynomial.natDegree_zero, Nat.zero_le]
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).mpr hd)
  have hr : P = Polynomial.reflect n Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro t ht
    have hn : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero hn)
    have he := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) t⁻¹ n Q hdeg
    simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, inv_pow] at he
    change P.eval t = (Polynomial.reflect n Q).eval t
    have hscale : t • (p + t⁻¹ • α) = α + t • p := by
      rw [smul_add, smul_inv_smul₀ hn, add_comm]
    rw [hP, ← hscale, topPowerIntegral_smul, ← hQ, ← he, mul_comm (t ^ n),
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hn), mul_one]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Nat.cast_zero, zero_add, zero_add, mul_one, hr, Polynomial.coeff_reflect,
    Polynomial.revAt_le hn, ← hS, coeff_topPower_polynomial hp α hd hQ S,
    hS, Nat.choose_symm hn, Nat.choose_one_right]

/-- The explicit volume solver gives one correction at the exact mixed ratio. -/
theorem mixed_ratio_pairing [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hS : S.card = n - 1) :
    0 < mixedPowerIntegral hp α S ∧
      0 < topPowerIntegral hp α / ((n : ℝ) * mixedPowerIntegral hp α S) ∧
      ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
        (topPowerIntegral hp α / ((n : ℝ) * mixedPowerIntegral hp α S)) * pair hp L p ≤
          pair hp L α + u (transpose hp L) := by
  obtain ⟨Q, _, hQ⟩ := topPowerIntegral_polynomial hp α p
  have h := ratio_pairing hp ha hv hy hQ
  rw [derivative_eq_mixed hp hQ hS] at h
  exact ⟨pos_of_mul_pos_right h.1 (Nat.cast_nonneg _), h.2⟩

end KAWA.Mass
