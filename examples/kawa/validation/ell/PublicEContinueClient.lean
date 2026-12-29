module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # All normalized parameters and the prescribed exponential at the endpoint -/

namespace KAWA.Elliptic
open Set
open scoped Manifold ContDiff ComplexOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [NeZero n] [ConnectedSpace X]
  {p : ↥(closedForms n X)}
  (hp : IsKahler p) (F : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : X)
  (hb : ∀ (e : Chart n X) z, z ∈ e.val.target →
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ z ∈ W ∧ W ⊆ e.val.target ∧
      ∀ m : ℕ, 0 < m → ∃ C : ℝ,
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯),
          0 < k → u x₀ = 0 → IsKahler (p + ddC n X u) →
          (∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)) →
          ∀ y ∈ W, ‖iteratedFDeriv ℝ m (u ∘ e.val.symm) y‖ ≤ C)
  (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (r c : ℝ) (u : X → ℝ),
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
    (∀ j : Chart n X, ∀ z ∈ j.val.target,
      (metricMatrix q j z + chartLevi u j z).PosDef ∧
      Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
        (metricMatrix q j z).det.re) = r * F (j.val.symm z) - c) →
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ u)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

include hb hreg in
example :
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) :=
  path_exists_of_local_bounds hp F x₀ hb hreg

include hb hreg in
example :
    ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧ IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (F x) := by
  obtain ⟨k,u,hk,hu,hq,he⟩ := path_exists_of_local_bounds hp F x₀ hb hreg 1
    (right_mem_Icc.mpr zero_le_one)
  exact ⟨k,u,hk,hu,hq,fun x ↦ by simpa only [one_mul] using he x⟩

assert_no_sorry KAWA.Elliptic.path_exists_of_local_bounds
#print axioms KAWA.Elliptic.path_exists_of_local_bounds

end KAWA.Elliptic
