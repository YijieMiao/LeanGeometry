module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Uniform estimates independent of the actual solution -/

section
noncomputable section
namespace KAWA.Elliptic
open KAWA.Yau
open KAWA.Mass
open Filter Set Matrix
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p α q : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (F : FunR) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ x, calabiFunction hp hq x ≤ C :=
  path_calabi hp F

example (hp : IsKahler p) (F : FunR)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (ht : K ⊆ e.val.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (_hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ 1 (q.val e) z‖ ≤ C :=
  path_metric_first hp F e hK ht

example (hp : IsKahler p) (F : FunR)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (ht : K ⊆ e.val.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0 < k →
      ∀ (u : FunR) (q : ↥(closedForms n X)) (_hq : IsKahler q), q = p + ddC n X u →
      (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) →
      ∀ z ∈ K, ‖fderiv ℝ (q.val e) z‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_one] using path_metric_first hp F e hK ht

assert_no_sorry path_calabi
assert_no_sorry path_metric_first
#print axioms path_calabi
#print axioms path_metric_first

end KAWA.Elliptic
