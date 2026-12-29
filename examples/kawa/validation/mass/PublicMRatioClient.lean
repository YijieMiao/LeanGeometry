module

import KAWAMass

import Mathlib.Util.AssertNoSorry

open KAWA KAWA.Mass
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α : ↥(closedForms n X)} {P : Polynomial ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry KAWA.Mass.ratio_product
assert_no_sorry KAWA.Mass.ratio_dual_estimate
assert_no_sorry KAWA.Mass.ratio_pairing

example [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α))
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p))
    {L : Test n X} (hl : L ∈ tests n X) (hz : transpose hp L = 0)
    (hpos : ∀ x, 0 < L p x) {t : ℝ} (ht : 0 < t) :
    P.eval t * pair hp L p ≤ (pair hp L α + t * pair hp L p) * P.derivative.eval t :=
  ratio_product hp ha hy hP hl hz hpos ht

example [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) :
    0 < P.derivative.eval 0 ∧ 0 < topPowerIntegral hp α / P.derivative.eval 0 ∧
      ∀ L ∈ tests n X, transpose hp L = 0 →
        (topPowerIntegral hp α / P.derivative.eval 0) * pair hp L p ≤ pair hp L α :=
  ratio_dual_estimate hp ha hv hy hP

example [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x)
    (hP : ∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) :
    0 < P.derivative.eval 0 ∧ 0 < topPowerIntegral hp α / P.derivative.eval 0 ∧
      ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
        (topPowerIntegral hp α / P.derivative.eval 0) * pair hp L p ≤
          pair hp L α + u (transpose hp L) :=
  ratio_pairing hp ha hv hy hP

-- The volume polynomial is constructed from the given forms.
example [Nonempty X] [NeZero n] (hp : IsKahler p)
    (ha : IsNef n X (classOf n X α)) (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    ∃ P : Polynomial ℝ, (∀ t : ℝ, P.eval t = topPowerIntegral hp (α + t • p)) ∧
      0 < P.derivative.eval 0 ∧ 0 < topPowerIntegral hp α / P.derivative.eval 0 ∧
      ∃ u : (FunR →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ, ∀ L ∈ tests n X,
        (topPowerIntegral hp α / P.derivative.eval 0) * pair hp L p ≤
          pair hp L α + u (transpose hp L) := by
  obtain ⟨Q, _, hQ⟩ := topPowerIntegral_polynomial hp α p
  exact ⟨Q, hQ, ratio_pairing hp ha hv hy hQ⟩

#print axioms KAWA.Mass.ratio_product
#print axioms KAWA.Mass.ratio_dual_estimate
#print axioms KAWA.Mass.ratio_pairing
