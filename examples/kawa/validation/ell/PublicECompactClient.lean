module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Testing spatial compactness and passage to the normalized endpoint -/

namespace KAWA.Elliptic
open Set Filter
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (u : ℕ → FunR) (f : X → ℝ)
    (ht : TendstoUniformly (fun j ↦ ⇑(u j)) f atTop)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
        ∀ m : ℕ, 0 < m → ∃ C : ℝ, ∀ j, ∀ y ∈ W,
          ‖iteratedFDeriv ℝ m (u j ∘ e.val.symm) y‖ ≤ C) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ f :=
  contMDiff_of_uniform_limit u f ht hb

variable [T2Space X] [CompactSpace X] [NeZero n] [ConnectedSpace X]
    {p : ↥(closedForms n X)}
    (hp : IsKahler p) (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : X)
    (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
        ∀ m : ℕ, 0 < m → ∃ C : ℝ,
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯), 0 < k → u x₀ = 0 →
            IsKahler (p + ddC n X u) →
            (∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)) →
            ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)

include hb in
example :
    IsClosed {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)} :=
  isClosed_path_of_local_bounds hp F x₀ hb

-- Only the parameters are assumed to tend to the endpoint.
include hb in
example (s : ℕ → ℝ) (h₁ : Tendsto s atTop (𝓝 1))
    (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1)
    (h : ∀ j, ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧ IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s j * F x)) :
    ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧ IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (F x) := by
  have hclosed := isClosed_path_of_local_bounds hp F x₀ hb
  have hlim := hclosed.mem_of_tendsto h₁ (Eventually.of_forall fun j ↦ ⟨hs j,h j⟩)
  obtain ⟨k,u,hk,hu,hq,he⟩ := hlim.2
  exact ⟨k,u,hk,hu,hq,fun x ↦ by simpa only [one_mul] using he x⟩

assert_no_sorry KAWA.Elliptic.contMDiff_of_uniform_limit
assert_no_sorry KAWA.Elliptic.isClosed_path_of_local_bounds
#print axioms KAWA.Elliptic.contMDiff_of_uniform_limit
#print axioms KAWA.Elliptic.isClosed_path_of_local_bounds

end KAWA.Elliptic
