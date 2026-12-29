module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # A common atlas for spatial data and terminal traces -/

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

example :
    ∃ (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)),
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ closure (U i) ⊆ (e i).val.target ∧
        IsCompact (closure (U i))) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) ∧
      ∀ a : ℝ, 0 < a → a < 1 → ∀ f : FunR,
        ∃ g : ↥(chartForcing s e K a), ∀ x t, g.val.1 (x, t) = f x :=
  atlas_forcing n X

-- Two different exponents use the same sets and can represent the same
-- function, with identical values even at the two ends of the cylinder.
example :
    ∃ (s : Finset X) (e : X → Chart n X) (K : X → Set (Fin n → ℂ)),
      (∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) ∧
      ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → ∀ f : FunR,
        ∃ (g : ↥(chartForcing s e K a)) (h : ↥(chartForcing s e K b)),
          ∀ x, g.val.1 (x, 0) = f x ∧ h.val.1 (x, τ) = f x := by
  obtain ⟨s, e, K, _, _, _, hc, H⟩ := atlas_forcing n X
  refine ⟨s, e, K, hc, ?_⟩
  intro a b ha hal hb hbl f
  obtain ⟨g, hg⟩ := H a ha hal f
  obtain ⟨h, hh⟩ := H b hb hbl f
  exact ⟨g, h, fun x ↦ ⟨hg x 0, hh x τ⟩⟩

assert_no_sorry KAWA.Elliptic.atlas_forcing
#print axioms KAWA.Elliptic.atlas_forcing

end KAWA.Elliptic
