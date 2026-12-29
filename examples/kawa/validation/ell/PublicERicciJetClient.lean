module

import KAWAElliptic

import Mathlib.Util.AssertNoSorry

/-! # Compact subchart bounds for the full tensors and for each direction -/

namespace KAWA.Elliptic
open Set
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1700000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {p : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hp : IsKahler p) (F : FunR) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ (k : ℝ), 0 < k →
      ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
        (∀ x, relativeDet hp q x = k * Real.exp (s * F x)) → ∀ z ∈ K,
        let R := metricMatrix (ricciForm q hq) e
        ‖R z‖ ≤ B ∧ ‖fun i : Fin n ↦ wirtinger R z (Pi.single i 1)‖ ≤ B ∧
          ‖fun i : Fin n ↦ chernSymbol p e z i‖ ≤ B :=
  ricci_jet_bound hp F e hK hs

-- Fixing the exponent at one still permits every positive multiplier.
example (hp : IsKahler p) (F : FunR) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : ℝ), 0 < k → ∀ (q : ↥(closedForms n X)) (hq : IsKahler q),
      (∀ x, relativeDet hp q x = k * Real.exp (F x)) → ∀ z ∈ K, ∀ i : Fin n,
        ‖wirtinger (metricMatrix (ricciForm q hq) e) z (Pi.single i 1)‖ ≤ B ∧
          ‖chernSymbol p e z i‖ ≤ B := by
  obtain ⟨B,hB,H⟩ := ricci_jet_bound hp F e hK hs
  refine ⟨B,hB,fun k hk q hq he z hz i ↦ ?_⟩
  have h := H 1 (right_mem_Icc.mpr zero_le_one) k hk q hq
    (fun x ↦ by simpa only [one_mul] using he x) z hz
  exact ⟨(norm_le_pi_norm (fun j ↦ wirtinger (metricMatrix (ricciForm q hq) e) z
      (Pi.single j 1)) i).trans h.2.1,
    (norm_le_pi_norm (fun j ↦ chernSymbol p e z j) i).trans h.2.2⟩

assert_no_sorry KAWA.Elliptic.ricci_jet_bound
#print axioms KAWA.Elliptic.ricci_jet_bound
end KAWA.Elliptic
