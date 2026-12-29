module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # An actual positive solution near an arbitrary Kähler metric -/

section
noncomputable section
namespace KAWA.Elliptic
open Filter Set LeanGeometry
open scoped Topology Manifold ContDiff NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 480000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Icc (0 : ℝ) 1)
local notation "G" => (chartForcing s e K a)
local notation "D" => (potentialDomain s e K U a)
local notation "P" => ChartPoints s K
local notation "π" => (chartPoint (s := s) (K := K) e)
local notation "T" => (potentialTime (s := s) (e := e) (K := K) (U := U) (α := a))
local notation "τ" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : ↥J)
open scoped ComplexOrder
open KAWA.Mass
variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example [NeZero n] [ConnectedSpace X] (hp : IsKahler p) (f : FunR) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ (u : X → ℝ) (c : ℝ),
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (u ∘ j.val.symm) z) ∧
      LocallyHolderHessian n (1/2) u ∧
      ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi u j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi u j z).det.re /
          (metricMatrix p j z).det.re) = r * f (j.val.symm z) - c :=
  local_log_holder hp f

assert_no_sorry LocallyHolderHessian
#print axioms LocallyHolderHessian
assert_no_sorry terminal_hessian
#print axioms terminal_hessian
assert_no_sorry local_log_holder
#print axioms local_log_holder

end KAWA.Elliptic
