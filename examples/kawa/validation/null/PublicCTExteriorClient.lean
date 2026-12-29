module

import KAWANull

import Mathlib.Util.AssertNoSorry

noncomputable section
namespace KAWA.CT
open Filter Set MeasureTheory Function TopologicalSpace
open scoped Manifold ContDiff Topology MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b p : ↥(closedForms n X)} {u v : X → WithBot ℝ} {c d : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

assert_no_sorry exterior_of_products
assert_no_sorry nef_exterior
assert_no_sorry paste_upper

example {Y : Type*} [TopologicalSpace Y]
    {π : Y → X} (hp : IsProperMap π) (hs : Function.Surjective π)
    (hb : IsKahler b) (hn : IsNef n X (classOf n X p))
    (hc : 0 < c) (hd : 0 < d)
    {W : Set X} (ho : IsOpen W)
    (hu : ∀ x ∈ closure W, ContinuousAt u x) (hv : Continuous v)
    (hl : ∀ x ∈ W, UpperLeviAt b p c u x) (hg : ∀ x, UpperLeviAt b p d v x)
    (hpole : ∀ x ∈ frontier W, v x = ⊥ → u x = ⊥)
    (hmodels : ∀ y ∈ π ⁻¹' (frontier W ∩ {x | v x = ⊥}),
      ∃ (m : ℕ) (z : Fin m → Y → ℂ) (α β : Fin m → ℝ) (r s : ℝ) (g k : Y → ℝ),
      0 < r ∧ (∀ i, 0 < α i ∧ 0 < β i ∧ ContinuousAt (z i) y) ∧
      ContinuousAt g y ∧ ContinuousAt k y ∧
      ∀ᶠ t in 𝓝 y,
        u (π t) = poleLog r (∏ i, (‖z i t‖ ^ 2) ^ (α i)) + ↑(g t) ∧
        v (π t) = poleLog s (∏ i, (‖z i t‖ ^ 2) ^ (β i)) + ↑(k t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ (ρ : FunR) (ψ : X → WithBot ℝ),
        (∀ x, 0 < ρ x) ∧ Continuous ψ ∧ 0 < min c (τ^2*d) ∧
        (∀ x, UpperLeviAt b p (min c (τ^2*d)) ψ x) ∧
        (∀ x ∈ W, ψ x = max (u x) (scaledBranch τ (ρ x) (v x) + ↑C)) ∧
        (∀ x ∉ W, ψ =ᶠ[𝓝 x] fun y ↦ scaledBranch τ (ρ y) (v y) + ↑C) ∧
        (∀ x ∈ W, v x = ⊥ → u x ≠ ⊥ → ψ =ᶠ[𝓝 x] u) ∧
        ∀ x, ψ x = ⊥ ↔ v x = ⊥ ∧ (x ∈ W → u x = ⊥) :=
  exterior_of_products hp hs hb hn hc hd ho hu hv hl hg hpole hmodels

assert_no_sorry exterior_of_local_products

example
    (hb : IsKahler b) (hn : IsNef n X (classOf n X p))
    (hc : 0 < c) (hd : 0 < d)
    {W : Set X} (ho : IsOpen W)
    (hu : ∀ x ∈ closure W, ContinuousAt u x) (hv : Continuous v)
    (hl : ∀ x ∈ W, UpperLeviAt b p c u x) (hg : ∀ x, UpperLeviAt b p d v x)
    (hpole : ∀ x ∈ frontier W, v x = ⊥ → u x = ⊥)
    (hmodel : ∀ x ∈ frontier W, v x = ⊥ →
      ∃ (U : Set X) (_ : IsOpen U) (_ : x ∈ U) (Y : Type*) (_t : TopologicalSpace Y)
        (π : Y → U), IsProperMap π ∧ Function.Surjective π ∧
        ∀ y, (π y : X) = x →
          ∃ (m : ℕ) (z : Fin m → Y → ℂ) (α β : Fin m → ℝ) (r s : ℝ) (g k : Y → ℝ),
          0 < r ∧ (∀ i, 0 < α i ∧ 0 < β i ∧ ContinuousAt (z i) y) ∧
          ContinuousAt g y ∧ ContinuousAt k y ∧
          ∀ᶠ t in 𝓝 y,
            u (π t) = poleLog r (∏ i, (‖z i t‖ ^ 2) ^ (α i)) + ↑(g t) ∧
            v (π t) = poleLog s (∏ i, (‖z i t‖ ^ 2) ^ (β i)) + ↑(k t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ (ρ : FunR) (ψ : X → WithBot ℝ),
        (∀ x, 0 < ρ x) ∧ Continuous ψ ∧ 0 < min c (τ^2*d) ∧
        (∀ x, UpperLeviAt b p (min c (τ^2*d)) ψ x) ∧
        (∀ x ∈ W, ψ x = max (u x) (scaledBranch τ (ρ x) (v x) + ↑C)) ∧
        (∀ x ∉ W, ψ =ᶠ[𝓝 x] fun y ↦ scaledBranch τ (ρ y) (v y) + ↑C) ∧
        (∀ x ∈ W, v x = ⊥ → u x ≠ ⊥ → ψ =ᶠ[𝓝 x] u) ∧
        ∀ x, ψ x = ⊥ ↔ v x = ⊥ ∧ (x ∈ W → u x = ⊥) :=
  exterior_of_local_products hb hn hc hd ho hu hv hl hg hpole hmodel

end KAWA.CT
