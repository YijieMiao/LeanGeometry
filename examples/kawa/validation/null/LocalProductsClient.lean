import KAWANull
open KAWA KAWA.CT Set Filter
open scoped ContDiff Manifold Topology
noncomputable section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b a : ↥(closedForms n X)} {u v : X → WithBot ℝ} {ε γ : ℝ}
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
local notation "Smooth" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hb : IsKahler b) (hnef : IsNef n X (classOf n X a))
    (hε : 0 < ε) (hγ : 0 < γ) {W : Set X} (ho : IsOpen W)
    (hu : ∀ z ∈ closure W, ContinuousAt u z) (hv : Continuous v)
    (hi : ∀ z ∈ W, UpperLeviAt b a ε u z) (he : ∀ z, UpperLeviAt b a γ v z)
    (hp : ∀ z ∈ frontier W, v z = ⊥ → u z = ⊥)
    (h : ∀ z ∈ frontier W, v z = ⊥ →
      ∃ (B : Set X) (_ : IsOpen B) (_ : z ∈ B) (Y : Type*) (_t : TopologicalSpace Y)
        (π : Y → B), IsProperMap π ∧ Function.Surjective π ∧
        ∀ y, (π y : X) = z →
          ∃ (m : ℕ) (w : Fin m → Y → ℂ) (p q : Fin m → ℝ) (r s : ℝ) (g k : Y → ℝ),
          0 < r ∧ (∀ i, 0 < p i ∧ 0 < q i ∧ ContinuousAt (w i) y) ∧
          ContinuousAt g y ∧ ContinuousAt k y ∧
          ∀ᶠ t in 𝓝 y,
            u (π t) = poleLog r (∏ i, (‖w i t‖ ^ 2) ^ (p i)) + ↑(g t) ∧
            v (π t) = poleLog s (∏ i, (‖w i t‖ ^ 2) ^ (q i)) + ↑(k t)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      ∃ (ρ : Smooth) (Φ : X → WithBot ℝ), (∀ z, 0 < ρ z) ∧ Continuous Φ ∧
       0 < min ε (ν^2*γ) ∧ (∀ z, UpperLeviAt b a (min ε (ν^2*γ)) Φ z) ∧
       (∀ z ∈ W, Φ z = max (u z) (scaledBranch ν (ρ z) (v z) + ↑A)) ∧
       (∀ z ∉ W, Φ =ᶠ[𝓝 z] fun t ↦ scaledBranch ν (ρ t) (v t) + ↑A) ∧
       (∀ z ∈ W, v z = ⊥ → u z ≠ ⊥ → Φ =ᶠ[𝓝 z] u) ∧
       ∀ z, Φ z = ⊥ ↔ v z = ⊥ ∧ (z ∈ W → u z = ⊥) :=
  exterior_of_local_products hb hnef hε hγ ho hu hv hi he hp h
end
