module

import KAWAElliptic
import KAWAYau
import Mathlib.Util.AssertNoSorry

/-! # Test the precise scope of removing the former smooth solver argument

The statement between the outer parentheses repeats the entire solver
premise from KAWA.Mass.ratio_realization. For a nonempty compact Kähler
manifold in positive dimension it is equivalent to connectedness.
This test makes no assertion about the necessity of connectedness for
any specific choice of the nef form.
-/

noncomputable section
namespace KAWA.Compatibility
open Set
open scoped ContDiff Manifold
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [Nonempty X] [NeZero n]
  {p α : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem solver_iff_connected (hp : IsKahler p) :
    (∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) ↔ ConnectedSpace X := by
  constructor
  · intro h
    refine connectedSpace_iff_clopen.mpr ⟨inferInstance,?_⟩
    intro s hs
    by_cases h₁ : s = ∅
    · exact Or.inl h₁
    right
    by_contra h₂
    obtain ⟨ρ,hρ,he⟩ := Yau.incompatible_density hp hs (nonempty_iff_ne_empty.mpr h₁)
      (nonempty_compl.mpr h₂)
    exact he (h p hp ρ hρ)
  · intro h
    exact Elliptic.prescribed_volume hp

/-- Reuse the new theorem on every input allowed by the old premise.
No use of the old conditional proof is needed for this call. -/
private theorem old_inputs (hp : IsKahler p) (ha : IsNef n X (classOf n X α))
    (hv : 0 < topPowerIntegral hp α)
    (hy : ∀ b : ↥(closedForms n X), IsKahler b → ∀ ρ : FunR,
      (∀ x, 0 < ρ x) → ∃ (q : ↥(closedForms n X)) (k : ℝ),
        IsKahler q ∧ classOf n X q = classOf n X b ∧ 0 < k ∧
          ∀ x, relativeDet hp q x = k * ρ x) :
    let M := mixedPowerIntegral hp α (Finset.univ.erase (0 : Fin n))
    let t := topPowerIntegral hp α / ((n : ℝ) * M)
    0 < M ∧ 0 < t ∧ Mass.HasLocalRealization hp α t := by
  let : ConnectedSpace X := (solver_iff_connected hp).mp hy
  exact Elliptic.ratio_realization hp ha hv

assert_no_sorry solver_iff_connected
assert_no_sorry old_inputs
#print axioms solver_iff_connected
#print axioms old_inputs

end KAWA.Compatibility
