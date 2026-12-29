module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry


/-!
# Continuation along the Calabi path with Hölder Hessian control

Graph compactness and the Calabi estimate give the C² closedness step.
The remaining regularity assumption concerns single solutions only.
-/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau Set Filter
open scoped Topology Manifold ContDiff ComplexOrder
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [NeZero n] [ConnectedSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (r c : ℝ) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = r * F (j.val.symm z) - c) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    IsClosed {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x)} := by
  exact isClosed_path_of_holder_regular hp F x₀ hreg

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    (hreg : ∀ (q : ↥(closedForms n X)) (_ : IsKahler q) (r c : ℝ) (u : X → ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) →
      LocallyHolderHessian n (1/2) u →
      (∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix q j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix q j z + chartLevi u j z).det.re /
          (metricMatrix q j z).det.re) = r * F (j.val.symm z) - c) →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ u) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ (k : ℝ) (u : FunR), 0 < k ∧ u x₀ = 0 ∧
      IsKahler (p + ddC n X u) ∧
      ∀ x, relativeDet hp (p + ddC n X u) x = k * Real.exp (s * F x) := by
  exact path_exists_of_holder_regular hp F x₀ hreg

assert_no_sorry isClosed_path_of_holder_regular
assert_no_sorry path_exists_of_holder_regular
#print axioms isClosed_path_of_holder_regular
#print axioms path_exists_of_holder_regular
end KAWA.Elliptic
