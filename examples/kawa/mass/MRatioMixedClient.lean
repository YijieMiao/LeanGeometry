module

import MRatioMixed
import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {P : Polynomial ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

variable {S : Finset (Fin n)}

assert_no_sorry KAWA.Mass.derivative_eq_mixed
assert_no_sorry KAWA.Mass.mixed_ratio_pairing

example [NeZero n] (hp : IsKahler p)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) (hS : S.card = n - 1) :
    P.derivative.eval 0 = (n : ℝ) * mixedPowerIntegral hp α S :=
  derivative_eq_mixed hp hP hS

example [Nonempty X] [NeZero n] (hp : IsKahler p)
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
          pair hp L α + u (transpose hp L) :=
  mixed_ratio_pairing hp ha hv hy hS

-- Reserve the first slot for the Kähler form, using α in every other slot.
example [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    0 < M ∧ 0 < topPowerIntegral hp α / ((n : ℝ) * M) ∧
      ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
        (topPowerIntegral hp α / ((n : ℝ) * M)) * pair hp L p ≤
          pair hp L α + u (transpose hp L) := by
  have hs : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact mixed_ratio_pairing hp ha hv hy hs

#print axioms KAWA.Mass.derivative_eq_mixed
#print axioms KAWA.Mass.mixed_ratio_pairing
