module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # A terminal parameter with no smoothness assumption on the limit -/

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

variable [NeZero n] [ConnectedSpace X]

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    (σ κ : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, σ i ∈ Icc (0:ℝ) 1)
    (hk : ∀ i, 0 < κ i) (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    {r : ℝ} (hr : Tendsto σ atTop (𝓝 r))
    {f : X → ℝ} (ht : ∀ x, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) :
    (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
      LocallyHolderHessian n (1/2) f ∧
      ∃ b : ℝ, 0 < b ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi f j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
          (metricMatrix p j z).det.re) = r * F (j.val.symm z) - (-Real.log b) :=
  path_limit_holder hp F x₀ σ κ u hs hk hu hq he hr ht

example (hp : IsKahler p) (F : FunR) (x₀ : X)
    (σ κ : ℕ → ℝ) (u : ℕ → FunR) (hs : ∀ i, σ i ∈ Icc (0:ℝ) 1)
    (hk : ∀ i, 0 < κ i) (hu : ∀ i, u i x₀ = 0) (hq : ∀ i, IsKahler (p + ddC n X (u i)))
    (he : ∀ i x, relativeDet hp (p + ddC n X (u i)) x = κ i * Real.exp (σ i * F x))
    (hr : Tendsto σ atTop (𝓝 1)) :
    ∃ f : X → ℝ, f x₀ = 0 ∧
      (∀ j : Chart n X, ∀ z ∈ j.val.target, ContDiffAt ℝ 2 (f ∘ j.val.symm) z) ∧
      LocallyHolderHessian n (1/2) f ∧
      ∃ b : ℝ, 0 < b ∧ ∀ j : Chart n X, ∀ z ∈ j.val.target,
        (metricMatrix p j z + chartLevi f j z).PosDef ∧
        Real.log ((metricMatrix p j z + chartLevi f j z).det.re /
          (metricMatrix p j z).det.re) = F (j.val.symm z) - (-Real.log b) := by
  obtain ⟨f,φ,_,_,hf,hc'⟩ := path_subsequence_holder hp F x₀ σ κ u hs hk hu hq he hr
  exact ⟨f,hf,by simpa only [one_mul] using hc'⟩

assert_no_sorry path_subsequence_holder
assert_no_sorry path_limit_holder
#print axioms path_subsequence_holder
#print axioms path_limit_holder

end KAWA.Elliptic
